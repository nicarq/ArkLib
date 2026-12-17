# Local Akita completeness research

The [research log](akita-completeness/README.md) records attempts to justify honest witness bounds at the original proof size. The full completeness claim is open. This private working archive includes source snapshots, research correspondence with a model, machine-local paths, experimental data, failure cases, proofs and reproduction logs. Keep it local. Any future public contribution needs separate preparation and attribution.

Start with the [consecutive-block result](akita-completeness/consecutive/argument.md). These experiments live outside the ArkLib library and test targets. Their Lean files have a separate checker. To verify the archived bytes and reproduce the consecutive-block result from the checkout root, use a populated Lake package cache.

~~~sh
export MATHLIB_PACKAGES="$(git rev-parse --show-toplevel)/.lake/packages"
cd research/akita-completeness
shasum -a 256 --check --quiet manifest.sha256
bash consecutive/replay.sh --local
~~~

Older experiments have their own tool and path assumptions. The archive preserves the original evidence, including negative results. The manifest covers each file below this directory's research subfolder except the manifest itself.
