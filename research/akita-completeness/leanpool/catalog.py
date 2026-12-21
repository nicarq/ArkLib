import argparse
import hashlib
import json
import sys


def digest(data):
    return hashlib.sha256(data).hexdigest()


def inventory(sources, notes):
    return {
        module: (digest(data), notes.get(module, ""))
        for module, data in sources.items()
    }


def encode(records, sources, notes):
    content = "".join(
        json.dumps(row, sort_keys=True, ensure_ascii=False) + "\n" for row in records
    )
    identity = json.dumps(inventory(sources, notes), ensure_ascii=False)
    key = digest((identity + "\n" + content).encode())
    return json.dumps({"sha256": key}) + "\n" + content


def extract(folder, declarations, sources, notes):
    terms = json.loads((folder / "terms.json").read_text())
    detail = {t["name"]: t for t in terms}
    visible = {d["name"] for d in declarations}
    if not visible.issubset(detail):
        raise ValueError(f"Missing declarations {sorted(visible - detail.keys())}")

    def dependencies(names):
        seen = set()
        stack = list(names)
        while stack:
            n = stack.pop()
            if n in seen:
                continue
            seen.add(n)
            if n not in visible:
                stack.extend(detail[n]["signature"])
                stack.extend(detail[n]["body"])
        return sorted(visible & seen)

    records = []
    for d in sorted(
        declarations, key=lambda d: (d["module"], d["line"] or 0, d["name"])
    ):
        term = detail[d["name"]]
        if d["module"] != term["module"]:
            raise ValueError(f"Wrong module for {d['name']}")
        records.append(
            dict(
                d,
                type=" ".join(term["type"].split()),
                signature=dependencies(term["signature"]),
                body=dependencies(term["body"]),
            )
        )
    return encode(records, sources, notes)


def read(path, sources, notes):
    snapshot = path.read_text()
    items = [json.loads(line) for line in snapshot.splitlines()[1:]]
    if encode(items, sources, notes) != snapshot:
        raise ValueError("Stale or corrupt theorem index. Rebuild with --prepare")
    for d in items:
        module = d["module"]
        source = (
            "Statement.lean"
            if module == "Statement"
            else f"pool/modules/{module[5:]}.lean"
        )
        d.update(
            file=source,
            sha256=digest(sources[module]),
            note=notes.get(module, ""),
        )
    return items


def is_match(name, query):
    return name == query or name.endswith("." + query)


def graph_filter(items, args):
    edges = {r["name"]: set(r["body"] + r["signature"]) for r in items}
    subject = args.uses or args.used_by
    if not subject:
        return set(edges)
    roots = {k for k in edges if is_match(k, subject)}
    if len(roots) != 1:
        raise ValueError(
            f"Expected one declaration for {subject}, found {sorted(roots)}"
        )
    if args.uses:
        reverse = {name: set() for name in edges}
        for name, used in edges.items():
            for dep in used:
                reverse[dep].add(name)
        edges = reverse
    wanted = set()
    todo = list(roots)
    while todo:
        for dep in edges[todo.pop()] - wanted - roots:
            wanted.add(dep)
            if args.transitive:
                todo.append(dep)
    return wanted


def search(items, argv):
    parser = argparse.ArgumentParser(
        description="Search checked Lean declarations and terms"
    )
    parser.add_argument(
        "words", nargs="*", help="match all terms in the name, type, module or note"
    )
    parser.add_argument(
        "--kind", default="theorem", help="theorem (default), def, inductive or all"
    )
    parser.add_argument(
        "--generated",
        action="store_true",
        help="include declarations with no source location",
    )
    parser.add_argument("--module")
    parser.add_argument("--name")
    parser.add_argument("--type")
    parser.add_argument("--json", action="store_true")
    parser.add_argument("--limit", type=int)
    graph = parser.add_mutually_exclusive_group()
    graph.add_argument("--uses", metavar="NAME", help="find declarations that use NAME")
    graph.add_argument("--used-by", metavar="NAME", help="find inputs to NAME")
    parser.add_argument("--transitive", action="store_true")
    args = parser.parse_args(argv)
    if args.limit is not None and args.limit < 1:
        parser.error("limit must be positive")
    if args.transitive and not (args.uses or args.used_by):
        parser.error("transitive search needs a dependency query")
    allowed = graph_filter(items, args)
    results = []
    for d in items:
        if d["line"] is None and not args.generated:
            continue
        if d["name"] not in allowed or args.kind not in ("all", d["kind"]):
            continue
        if args.module and not is_match(d["module"], args.module):
            continue
        if args.name and args.name.casefold() not in d["name"].casefold():
            continue
        if args.type and args.type.casefold() not in d["type"].casefold():
            continue
        text = " ".join(d[k] for k in ("name", "type", "module", "note")).casefold()
        if all(word.casefold() in text for word in args.words):
            results.append(d)
    results = results[: args.limit]
    if args.json:
        print(json.dumps(results, ensure_ascii=False))
    else:
        for d in results:
            print(f"{d['name']}  {d['file']}#{d['line']}")
            print(f"  {d['type']}")
        if not results:
            print("No matching declarations", file=sys.stderr)
