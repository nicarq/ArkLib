"""Recompute written-proof arithmetic, archive cross-checks and recorded diagnostics."""

import argparse
import concurrent.futures
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
STUDY = HERE.parent
SECTIONS = {
    "inactive_openings": [f"inactive/{s}" for s in ("op", "nine", "hy")],
    "inactive_admission": ["inactive/cellcaps", "inactive/admission"],
    "inactive_spectral": ["inactive/spectraladmission"],
    "direct_rotations": ["l3/direct", "l3/rotation", "l3/overlap"],
    "middle_actual": [
        "universal/obstruction",
        "universal/bypass",
        "universal/dual",
        "universal/pair_obstruction",
        "universal/spaced_obstruction",
        "universal/group_budget",
    ],
    "triple_price": ["universal/tripleprice"],
    "four_draw": ["universal/fourdraw"],
    "tilted_source": ["universal/tiltedsource", "universal/multiscan"],
    "fixed_observations": [
        "universal/sixcolumns",
        "universal/thirdrow",
        "universal/spacedtriple",
    ],
    "adjacent_products": [
        "universal/dualpair",
        "universal/fixedrow",
        "universal/threeanchors",
    ],
    "adjacent_middle": [
        "universal/steppedmiddle",
        "universal/mixedmiddle",
        "universal/adjacentmiddle",
    ],
    "affine_third": [
        "universal/leafprice",
        "universal/projectionprice",
        "universal/fixedhigh",
    ],
    "inactive_gaussian": ["universal/direction", "inactive/rawlaw", "inactive/bases"],
    "inactive_rank": [f"inactive/{s}" for s in ("middle", "mac", "ray", "aggregate")],
    "inactive_bits": ["inactive/binary", "inactive/compression"],
    "source_support": [
        f"inactive/{s}"
        for s in (
            "capacity",
            "pairgap",
            "pivot",
            "sharpen",
            "compact",
            "lane",
            "qone",
            "bands",
        )
    ],
    "inner_shell": ["incidence"],
    "basics": [
        "roots",
        "thresholds",
        "grid",
        "paired/replay",
        ("paired/replay", "paired/replication.csv"),
    ],
    "sensitivity": [
        f"sensitivity/{s}"
        for s in ("verify", "nonce", "independent", "stronger", "band", "clip")
    ],
    "signs": [
        f"l3/{s}"
        for s in ("benchmark", "certificate", "table", "eaton", "audit", "verify")
    ],
    "no_local": [
        "universal/guards",
        "universal/guardhash",
        "universal/guard8",
        "universal/fourprice",
    ],
    "any_input": [
        "universal/anyhigh",
        ("universal/anywalk", "."),
        "universal/anytrace",
        "universal/anyproj",
    ],
    "response_opening": [
        "universal/lanedensity",
        "universal/bankrank",
        "universal/bankprice",
        "universal/bankconstant",
        "universal/banktwelve",
        "universal/bank24",
    ],
    "prepoint": ["universal/open8", "universal/rawspecial", "universal/rawsix"],
    "families": [
        "universal/sevenbands",
        "universal/edgeprice",
        "universal/regroup",
        "universal/frame7",
    ],
    "affine_rows": ["universal/eightbands", "universal/positions"],
    "deficient": ["universal/onlywhole", "universal/fullstripe", "universal/coset"],
    "word_bases": [
        "universal/wordbases",
        "universal/relations",
        "universal/carryrange",
    ],
    "double_difference": [
        "universal/rankcarry",
        "universal/rankshared",
        "universal/halfbands",
        "universal/quarterbands",
    ],
    "response_bias": [
        "universal/sourcebias",
        "universal/universalmean",
        "universal/lowbias",
        "universal/qlow",
        "universal/actual",
        "universal/fourpositions",
        "universal/fromsource",
    ],
    "spectral_base": [
        "universal/middlemodel",
        "universal/weightedlow",
        "universal/spectralbase",
        "universal/polynomiallow",
        "universal/centeredlow",
    ],
    "opening_band": [
        "universal/openingband",
        "universal/interpolation",
        "universal/threeomit",
    ],
    "paired_low": ["universal/pairedlow"],
    "three_tiles": ["universal/triad", "universal/interleaved"],
    "coupled": ["universal/heldbands", "universal/coupled"],
    "high_charge": ["universal/highcharge"],
    "short_product": ["universal/shortproduct"],
    "short_endpoint": ["universal/shortendpoint"],
    "split_moment": ["universal/splitmoment"],
    "mask_floor": ["universal/maskfloor"],
    "third_floor": [
        "universal/thirdfloor",
        "universal/productfloor",
        "universal/singlefloor",
    ],
    "physical_traces": ["diagnostics/physical"],
    "shared_images": ["diagnostics/shared"],
    "fractional": ["diagnostics/fractional"],
    "response_test": ["diagnostics/response_test"],
    "response_profile": ["diagnostics/response_profile"],
    "certificate_frequency": ["diagnostics/certificate_frequency"],
    "entropy_rank": ["diagnostics/entropy_rank"],
    "mask_relations": ["diagnostics/mask_relations", "diagnostics/affine_profile"],
    "band_pair": [
        "diagnostics/band_pair",
        "diagnostics/band_edges",
        "diagnostics/band_fit",
        "diagnostics/band_rows",
        "diagnostics/joint_blocks",
        "diagnostics/joint_grid",
        "diagnostics/joint_masks",
        "diagnostics/joint_sources",
        "diagnostics/joint_raw",
        "diagnostics/joint_gate",
        "diagnostics/joint_parity",
        "diagnostics/joint_load",
        "diagnostics/joint_drift",
    ],
    "mask_moment": [
        "diagnostics/mask_moment",
        "diagnostics/mask_blocks",
        "diagnostics/mask_bias",
        "diagnostics/mask_weight",
        "diagnostics/mask_sources",
        "diagnostics/mask_bands",
    ],
    "residual_price": ["diagnostics/residual_price", "diagnostics/residual_tape"],
    "joint_entropy": [
        "diagnostics/joint_entropy",
        "diagnostics/joint_projection",
        "diagnostics/joint_response",
    ],
    "entropy_measure": ["diagnostics/entropy_measure"],
    "event_test": ["diagnostics/event_test"],
    "signed_shifts": ["diagnostics/shift_replay", "diagnostics/shift_budget"],
    "grouped_shortfall": [
        "diagnostics/balance",
        "diagnostics/balance_bound",
        "diagnostics/forced",
        "diagnostics/image_budget",
    ],
    "uniform_images": ["diagnostics/dense", "diagnostics/dense_law"],
    "retry_samples": ["universal/l3retry"],
    "retained": ["diagnostics/retained"],
    "pre_mask": ["universal/prescore", "universal/premean"],
    "four_endpoint": ["universal/fourendpoint"],
    "triple_middle": [
        "universal/triplemiddle",
        "universal/step_obstruction",
        "universal/triple_obstruction",
    ],
    "ratio_joint": ["universal/ratiojoint"],
    "triple_rank": [
        "universal/tiledcopy",
        "universal/linecomplete",
        "universal/mixedtriple",
        "universal/globaltriple",
    ],
    "three_endpoint": ["universal/threeendpoint"],
    "band_classes": ["universal/bandclasses", "universal/prefixweighted"],
    "two_tail": [
        "universal/certgrid",
        "universal/checkprice",
        "universal/implications",
    ],
    "affine_base": [
        "universal/twolists",
        "universal/affinebase",
        "universal/affineobstacle",
    ],
    "ortho_low": ["universal/ortholow", "universal/orthodirect", "universal/orthogaps"],
    "block_low": ["universal/blocklow", "universal/spacedlow"],
    "order_price": [
        "universal/orderprice",
        "universal/threeactive",
        "universal/sixlimits",
    ],
    "joint_test": ["universal/joint40", "universal/collision"],
    "joint_response": [
        "universal/tilegram",
        "universal/reach",
        "universal/fallback",
        "universal/setscharge",
        "universal/weighted40",
    ],
    "middle_response": [
        "universal/lowcharge",
        "universal/sharpone",
        "universal/middleonly",
    ],
    "high_pair": [
        "universal/fourthpair",
        "universal/tier174",
        "universal/highpair",
        "universal/vectorprice",
    ],
    "draw": ["universal/fourth", "universal/ordinary174", "universal/drawrange"],
    "hidden_images": [
        "universal/nativeexamples",
        "universal/halfbill",
        "universal/sorttile",
    ],
    "output": [
        "universal/rawface",
        "universal/critical",
        "universal/bandrange",
        "universal/outputtest",
    ],
    "single_plane": ["l3/spectrum1", "universal/spectralbill"],
    "contrast": ["terminal/roleprice", "terminal/rowanchor", "terminal/spectrumcap"],
    "tap_weights": ["universal/taptrace"],
    "last_suffix": [
        f"universal/{x}"
        for x in ("affinebit", "profile29", "formal270", "clipped16", "upper29")
    ],
    "input_barriers": ["universal/hiddenband", "universal/donorbarrier"],
    "last_bits": [
        "terminal/projective",
        "terminal/listprice",
        "terminal/penultimate",
        "terminal/totals5",
        "terminal/exterior",
        "terminal/z4",
        "terminal/tail",
        "precursor/separate4",
        "precursor/seedpower",
    ],
    "prefix_pairs": [
        f"universal/{s}"
        for s in (
            "affinepair",
            "fixedpair",
            "cut12",
            "pin4",
            "trimseed",
            "sumseed",
            "tracecut",
            "freepair",
            "twotiles",
            "highfull",
            "withopening",
            "openpoint",
            "decurve",
            "depair",
        )
    ],
    "dependent_four": [
        f"universal/{s}"
        for s in (
            "rootlanes",
            "donorrange",
            "splitphase",
            "openingrates",
            "wideproject",
            "dependentfour",
        )
    ],
    "mask_list": ["terminal/masklist"],
    "actual_matrix": [
        f"terminal/{s}"
        for s in (
            "lowerpair",
            "lowerphase",
            "lowfft",
            "actualprice",
            "unmarked",
            "singleopening",
            "rarecolumns",
            "onetrace",
            "shellbands",
            "retryfour",
            "eitherfour",
        )
    ],
    "power_split": ["terminal/maskpower"],
    "diagonal": ["terminal/residuebound", "terminal/periodicrow"],
    "mask_block": ["terminal/countheat", "terminal/countlift"],
    "unmarked_gradient": ["terminal/balanced", "terminal/velocity"],
    "trace_plane": ["terminal/traceplane"],
    "local_ranks": ["universal/gapgrid", "universal/gaptrace"],
    "last_raw": ["universal/bitline", "universal/high29rank", "universal/attainB1"],
    "partial_digits": ["universal/dyadic"],
    "middle_prediction": ["universal/middlepredict"],
    "all_low": ["universal/alllow", "universal/allscore", "universal/planeall"],
    "raw_low": [
        f"universal/{s}"
        for s in (
            "shiftcalc",
            "spanrun",
            "digitline",
            "blocked",
            "oneoutside",
            "outsidedefect",
            "adjacent",
        )
    ],
    "orbit_plane": ["terminal/orbitplane", "universal/multirole", "terminal/rolecap"],
    "spectrum": [
        "l3/spectrum",
        "l3/spectrum3",
        "l3/spectrum2",
        "l3/twotable",
        "l3/enhanced",
        "l3/spectral_test",
    ],
    "high_images": ["universal/lowcarry", "universal/plainhigh"],
    "dependent_root": ["universal/dshift"],
    "broader": ["universal/exterior126", "universal/broad"],
    "kept_six": ["universal/keptsix", "universal/mixedsix"],
    "raw_high": [
        f"universal/{s}" for s in ("axis", "innovate", "slotcollision", "modulation")
    ],
    "pairbound": ["universal/pairbound"],
    "prefix_price": ["l3/prefixprice", "l3/pairprice"],
    "earlier": ["l3/earlier", "l3/propagate", "l3/shift", "l3/shape", "l3/measure"],
    "tiles": [
        "l3/residual",
        "l3/residual2caps",
        ("l3/tiles", "--read", "l3/first.csv", "l3/second.csv"),
        ("l3/before_point", "--read", "l3/first_z.csv", "l3/second_z.csv"),
    ],
    "supports": [
        "../lowcost/tariffs",
        *[
            f"l3/dispersed/{s}"
            for s in (
                "layout",
                "cover",
                "gen",
                "split",
                "zero",
                "better",
                "pricing_audit",
            )
        ],
        *[f"l3/templates/{s}" for s in ("check", "fixed", "half")],
    ],
    "history": [
        "quadratic/certificate",
        "quadratic/replay",
        "quadratic/norm",
        ("quadratic/late", "--replay", "quadratic/first.csv", "quadratic/second.csv"),
    ],
    "masks": ["uniform/small", "uniform/uniform", "uniform/shifted"],
    "range": [
        (
            "uniform/range5",
            "--sample",
            "uniform/example.csv",
            "--read",
            "uniform/first.csv",
            "uniform/second.csv",
        ),
        ("uniform/audit_range", "uniform/first_range.csv", "uniform/second_range.csv"),
        "uniform/synthetic",
    ],
    "joint": ["precursor/odd", "precursor/layout", "precursor/integrate"],
    "precursor": ["precursor/z", "precursor/verify"],
    "rank": [
        "rank/check",
        "rank/scalar",
        "rank/exterior",
        "rank/tile",
        "rank/root",
        "rank/donor",
        "rank/family",
        "rank/windows",
        "rank/geom",
        "rank/opening",
        "rank/variant",
        "rank/next_rank",
        "rank/fullrank",
        "rank/wide",
        "rank/forward",
        "rank/exterior_local",
        "rank/middle",
        "rank/prefix",
        "rank/globalsetup",
        "rank/halving",
        "rank/qproof",
        "rank/outerlate",
        "rank/latest",
        "rank/firstnew",
        "rank/smallraw",
        "rank/lastbands",
    ],
    "arguments": [f"terminal/{s}" for s in ("raw", "fixed", "weighted")],
    "projection": ["l3/damping", "terminal/projection"],
    "universal": [
        f"universal/{name}"
        for name in (
            "marginal",
            "repeated",
            "repeatfive",
            "cycles",
            "phase10",
            "coloop",
            "phase150",
            "tilelaw",
            "partial3",
            "fourcolo",
            "few",
            "initial",
            "packetphase",
            "opening15",
            "edge15",
            "sixlate",
            "relaxed",
            "aperture",
            "triangular",
            "fourlate",
            "last22",
            "peer29",
            "peer29plus",
            "fiveplus",
            "swaporder",
            "repeatall",
            "twinB",
            "high42",
            "low28",
            "repeatH",
            "repeatC",
            "late42",
            "z24",
            "zpair",
            "local",
            "extraction",
            "weight",
            "strengthened",
            "suffix",
            "cover",
            "complete",
            "free",
            "separate",
            "band",
            "ten",
            "row23",
            "row29",
            "row15",
            "response",
            "grouped",
            "together",
            "group29",
            "smallrank",
            "lowbands",
            "merge",
            "opposite",
            "pairgroups",
            "fewer",
            "tenpairs",
            "damaged",
            "disjoint",
            "packet",
            "hole",
            "onehole",
            "twohole",
            "fourhole",
            "retain",
            "dependent",
            "arbitrary",
            "shape",
            "recovery",
            "pinned",
            "near",
            "nearjoint",
            "nofar",
            "extension",
            "extension41",
            "native_shape",
            "local264",
            "fourrank",
            "beyond",
            "pairedh",
            "fourbinary",
            "onewindow",
            "jointimage",
            "prefixhold",
            "beforef",
            "cuts",
            "cutupper",
            "cut21",
            "open12",
            "open14",
            "diagonal",
            "lastdrop",
            "raw60",
            "whole150",
            "wholedef",
            "onefresh",
            "firstpivot",
            "spreadraw",
            "keep",
            "padding",
            "outerbands",
            "bridge",
            "held",
            "mean",
            "cosine",
            "plane",
            "outer",
            "lift",
            "upper",
            "active",
            "sparse",
            "late",
            "fractional",
        )
    ],
    "periodic": ["universal/masks5", "universal/repeat", "universal/frequency"],
    "eleven_donors": ["universal/dense"],
    "five_donors": ["universal/m5", "universal/gram5", "universal/reserve"],
    "single_loss": ["universal/occupancy", "universal/omit"],
    "omitted": ["universal/missing"],
    "leading": [
        f"terminal/{name}"
        for name in (
            "plane4",
            "colorproof",
            "rayproof",
            "smooth4",
            "shape4",
            "perturb4",
            "cash4",
            "cashreplay",
            "linear4",
            "isolated4",
            "predict4",
            "fivepredict",
            "quad2",
            "fullray",
            "opened",
            "maskaverage",
            "proxy",
            "center",
            "covtab",
            "lowgrid",
            "phasegrid",
            "coverage",
            "mbudget",
            "wordprice",
            "energyS",
            "pairphase",
            "principal",
            "martcov",
            "bprice",
            "signtier",
            "biasprice",
            "jointquad",
            "finnermask",
            "thirdmask",
            "relax",
            "lowerprofile",
            "fourprofile",
            "dirprice",
            "dirlocal",
            "dirclip",
            "theta4",
            "thetaenum",
            "thetaclip",
            "outside",
            "energycouple",
            "fewplane",
            "fewangle",
            "plainprice",
            "marked",
            "tileprice",
            "splitprice",
            "hblcheck",
            "neartrace",
            "diagprice",
            "spreadH",
            "tiltsquare",
            "localtilt",
            "pairpoint",
            "adaptpoint",
            "gramprice",
            "radial",
            "tierprice",
            "centerphase",
            "lowphase",
            "before",
            "rayreplay",
        )
    ],
    "low_valuation": [
        f"universal/{n}"
        for n in (
            "valcaps",
            "rootatom",
            "geom",
            "bipartite",
            "highraw",
            "preprice",
            "harmony",
            "frontier",
            "suffixrows",
            "all8",
            "all9",
            "strip15",
            "strip29",
            "cyclic",
            "aperture2",
            "apertureB",
            "rawbits",
            "rawupper",
            "rawA",
            "cohort",
            "rowphase",
            "mixedphase",
            "extprice",
        )
    ],
    "marginal_l4": ["universal/low", "universal/middle", "universal/group4"],
    "affine_prices": [
        f"universal/{s}"
        for s in ("hashlaw", "transverse", "lastpair", "frozen64", "repeatedheld")
    ],
    "energy_extra": ["universal/high68", "universal/tilttrace"],
    "early_rows": [f"universal/{s}" for s in ("matphase", "earlytrace", "schurtrace")],
    "early_boost": ["universal/boost", "universal/exboost"],
    "mixed_costs": [
        f"terminal/{s}"
        for s in ("rowschur", "rowtier", "weightedgrid", "mixedcost", "tiltcohort")
    ],
    "structured_inputs": [
        f"universal/{s}"
        for s in (
            "sparse68",
            "broad8",
            "inactive6",
            "firstthree",
            "tenhigh",
            "pencil12",
            "projected28",
            "full18",
        )
    ],
    "trace_extension": [
        f"universal/{s}" for s in ("sharpfull", "pairphase", "periodictrace")
    ],
    "trace_general": [f"universal/{s}" for s in ("genc", "generaltrace")],
    "ten_openings": [
        f"terminal/{s}"
        for s in (
            "tenherm",
            "tenmerge",
            "tentiles",
            "tenz",
            "pergeom",
            "perprice",
            "sixfresh",
        )
    ],
    "wider_products": [
        f"universal/{s}" for s in ("widephase", "residue29", "mergephase")
    ],
    "peers": [f"universal/{s}" for s in ("peeling25", "carry18", "scalar18")],
    "openings_mixed": ["terminal/smoothfix", "terminal/weak3"],
    "exposed_prefix": [
        "universal/hashM",
        "universal/piecesM",
        "universal/raretrace",
        "terminal/rareM",
    ],
    "seed_tilt": ["universal/seedprice", "terminal/noM"],
    "seed_rank": [
        f"universal/{s}"
        for s in (
            "pin43",
            "pin45",
            "rawpin",
            "widepin",
            "seedone",
            "fixedseed",
            "seedlarge",
            "allseed",
        )
    ],
    "groups": [f"universal/{s}" for s in ("rankloss", "joints", "fourM", "five")],
    "column_groups": [
        f"universal/{s}"
        for s in ("tilejoint", "suffixcap", "dag80", "static48", "clipb")
    ],
    "adaptive": [f"universal/{s}" for s in ("roll", "star", "stark_checks", "adapt")],
    "measured": [
        f"universal/{s}"
        for s in (
            "everyraw",
            "smallbill",
            "threebands",
            "bill108",
            "halfspace",
            "fourbands",
            "bill114",
            "twohalf",
            "fivebands",
            "bill120",
            "resample",
            "rich",
            "middle",
            "quarters",
            "tworows",
            "lowmask",
            "bill122",
            "otherend",
            "bill125",
            "bothends",
            "bill128",
            "lowpair",
            "bill130",
            "longrows",
            "endpair",
            "bill136",
            "twobudgets",
            "lowtriple",
            "bill138",
            "parity",
            "sharedcell",
            "endtriple",
            "bill144",
            "bandpass",
            "earlyless",
            "fullbill",
        )
    ],
    "mask_share": [
        f"universal/{s}" for s in ("skewphase", "sharemean", "sharedpoint", "maskshare")
    ],
    "six_phase": [f"universal/{s}" for s in ("payphase", "sixphase", "activity")],
    "mixed_pair": ["universal/mixedpair"],
    "low_grid": ["universal/wholelow"],
    "six_outputs": ["universal/packrank", "universal/packed"],
    "phase_gain": ["universal/phasegain", "universal/phasetable"],
    "tilted_pairs": ["universal/ntilt", "universal/ngrade"],
    "opening_tails": ["universal/ojoin", "universal/omodel"],
    "nsite": [
        f"universal/{s}"
        for s in ("nopen", "nhit", "nfixed", "nprice", "nedge", "nshift", "nquant")
    ],
    "norm_profile": ["universal/nmid", "universal/ncurve", "universal/ncurvejoint"],
    "norm_blocks": [
        f"universal/{s}"
        for s in (
            "ncmid",
            "nprior",
            "ncert",
            "nquart",
            "nquartjoint",
            "nblocks",
            "nblockcert",
            "nblockjoint",
            "nverify",
        )
    ],
    "norm_swap": ["universal/ntiny", "universal/nswap", "universal/nswapjoint"],
    "critical": ["universal/divisor"],
    "rank_free": ["universal/singlegrid", "universal/rankslope"],
    "counts": ["universal/ncount"],
    "radii": ["universal/radii"],
    "trace_bins": ["universal/ncall", "universal/ncmoment"],
    "trace_tail": ["universal/nctail"],
    "trace_radii": ["universal/ncradii"],
    "trace_joint": ["universal/ncjoint"],
    "trace_weights": [
        f"universal/{s}" for s in ("ncap", "ncellaudit", "nholder", "nphases")
    ],
    "trace_held": [f"universal/{s}" for s in ("ncpgeo", "nfixedcp", "ncphold")],
    "origins": ["universal/cellorigin"],
    "neprice": ["universal/nweighted"],
    "quartic": [
        "terminal/signed",
        "terminal/quartic",
        "terminal/coherent",
        "terminal/outerplane",
        "terminal/highplane",
        "terminal/leafplane",
        "terminal/shelltilt",
        "terminal/shellprice",
        "terminal/shellfour",
        "terminal/shellfit",
        "terminal/shellcross",
        "terminal/adaptplane",
    ],
    "wide_price": [
        "universal/lag",
        "universal/maskgrade",
        "terminal/scatter",
        "universal/fcharge",
        "universal/periodcolumns",
    ],
    "structured": [
        f"universal/{s}"
        for s in (
            "residue",
            "fpacket",
            "fgrid",
            "fimages",
            "flate",
            "fprior",
            "fmissing",
            "fperiod",
        )
    ],
    "linear_combo": [
        f"universal/{name}"
        for name in ("rawlinear", "rawcaps", "linearcombo", "variablephase")
    ],
    "high_keys": ["universal/throughO", "universal/highkey"],
    "entropy_phase": ["universal/prioropen", "universal/renyiphase"],
    "matrix_inputs": ["terminal/shapecheck"],
    "local_high": [
        "universal/localouter",
        "universal/widelocal",
        "universal/localM",
        "universal/imagehash",
        "universal/smallgamma",
        "universal/sixhash",
    ],
    "regions": [
        "universal/halfpair",
        "universal/quarterpair",
        "universal/linearphase",
        "universal/projectedmean",
        "universal/slopeprice",
        "universal/freepoint",
        "universal/keep9more",
        "universal/tilt9",
    ],
    "twelve": [f"terminal/{k}" for k in ("keep9", "rank12", "cos12", "open12")],
    "paired_trace": [
        "universal/pairedtrace",
        "terminal/reflected",
        "terminal/pairedshape",
    ],
    "donors_l4": [
        f"terminal/{s}" for s in ("signgrid", "tworow", "signedlag", "onerow")
    ],
    "incidence": [
        f"terminal/{name}"
        for name in ("free4", "envelope4", "dualcert", "incidence4", "shiftcert")
    ],
    "middle": ["middle/spectrum"],
    "fifth": ["terminal/mat5", "terminal/rates5", "terminal/cert5"],
    "openings": ["terminal/cellcheck"],
    "mask_differences": [
        "precursor/lastcells",
        "precursor/slopes",
        "precursor/root64",
        "precursor/totaldegree",
        "precursor/staged",
    ],
    "fourth": [
        "terminal/point4",
        "terminal/cert4",
        "terminal/tilted4",
        "terminal/donor4",
        "terminal/column4",
        "terminal/spectral4",
        "terminal/high4",
    ],
    "terminal": [
        f"terminal/{s}"
        for s in (
            "terminal",
            "sharper",
            "split",
            "law",
            "pair",
            "l5",
            "four",
            "aggregate",
            "profile",
            "three",
            "bias",
            "combine",
            "e4",
            "all4",
            "prebits4",
            "finish3",
            "early",
            "first",
            "basis",
        )
    ],
}


def section(job, output):
    root = output / job
    root.mkdir()
    env = {k: v for k, v in os.environ.items() if not k.startswith("PYTHON")}
    env.setdefault("RUSTUP_TOOLCHAIN", "1.99.1")
    with tempfile.TemporaryDirectory(dir=root) as scratch:
        work = Path(scratch)

        def execute(name, cmd, inputs=None):
            target = root / (name + ".log")
            with target.open("xb") as log:
                run = subprocess.run(
                    cmd,
                    input=inputs.read_bytes() if inputs else None,
                    stdout=log,
                    stderr=subprocess.STDOUT,
                    cwd=work,
                    env=env,
                    check=False,
                )
            if run.returncode != 0:
                raise RuntimeError(f"{target}\n{target.read_text()[-2800:]}")
            print("ok", job, name, flush=True)
            return target

        def py(script, *args):
            return [sys.executable, "-B", HERE / (script + ".py"), *args]

        if job in {"fifth", "openings", "last_bits", "mask_differences"}:
            stem = "bins5" if job == "fifth" else "bins_o4"
            exe = work / stem
            if job == "last_bits":
                stem = "listbins"
            execute(
                "build",
                [
                    os.environ.get("CXX", "c++"),
                    "-std=c++17",
                    "-O3",
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    *(["-pthread"] if job == "last_bits" else []),
                    HERE / f"terminal/{stem}.cpp",
                    "-o",
                    exe,
                ],
            )
            if job == "last_bits":
                grid = execute("wave", py("terminal/listgrid"))
                hist = execute("counts", [exe], grid)
            else:
                hist = execute("counts", [exe])
            shutil.copyfile(hist, work / (stem + ".hist"))
        if job == "supports":
            shutil.copyfile(STUDY / "columnlaw/sparse/levels.txt", work / "levels.txt")
        for i, item in enumerate(SECTIONS[job]):
            script, *args = [item] if isinstance(item, str) else item
            name = f"{i:02}-{Path(script).name}"
            if script == "../lowcost/tariffs":
                file = execute(name, py(script, "prices.json"))
                if file.read_bytes() != (STUDY / "lowcost/tariffs.log").read_bytes():
                    raise ValueError("unexpected tariff grid")
            else:
                execute(
                    name,
                    py(script, *(a if a.startswith("-") else HERE / a for a in args)),
                )
        binaries = {
            "universal": "layout",
            "response_opening": "bankconstant",
            "prepoint": "open8",
            "high_pair": "highpair",
            "middle_response": "sharpone",
            "joint_response": "tilegram",
        }
        if job in binaries:
            program = binaries[job]
            exe = work / program
            execute(
                "build",
                [
                    env.get("CXX", "c++"),
                    "-std=c++20",
                    "-O3",
                    "-ftrapv",
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    HERE / f"universal/{program}.cpp",
                    "-o",
                    exe,
                ],
            )
            if job in {"high_pair", "middle_response", "joint_response"}:
                roots = (HERE / "Roots.lean").read_text().split("#[")[1].split("]")[0]
                numbers = list(map(int, roots.strip().strip(",").split(",")))
                assert len(numbers) == 256
                table = work / "roots.txt"
                bits = 34 if job == "high_pair" else 32
                table.write_text(
                    " ".join(str((x + 2 ** (bits - 1)) // 2**bits) for x in numbers)
                )
                execute(program, [exe], table)
                if job == "joint_response":
                    execute("reachprice", py("universal/reachprice", exe), table)
            else:
                execute(program, [exe])
        if job == "range":
            exe = work / "range"
            execute(
                "build",
                [
                    env.get("CXX", "c++"),
                    "-std=c++17",
                    "-O3",
                    "-ftrapv",
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    HERE / "uniform/range_exact.cpp",
                    "-o",
                    exe,
                ],
            )
            raw = execute(
                "synthetic", [exe, *sorted(f.name for f in work.glob("num*.i8"))]
            )
            execute("costs", py("uniform/audit_range", raw))
            costs = {
                r[-1]: int(r[1]) for r in map(str.split, raw.read_text().splitlines())
            }
            if (
                len(costs) != 8
                or not costs["num84.i8"] * 10**6 < 1491 * 2**42
                or not 5828 * 2**42 < costs["num76.i8"] * 10**6 < 5829 * 2**42
            ):
                raise ValueError("synthetic controls changed")
    return job


def main(args):
    args.out.mkdir(parents=True, exist_ok=False)
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        jobs = {
            pool.submit(section, job, args.out.resolve())
            for job in args.section or SECTIONS
        }
        for result in concurrent.futures.as_completed(jobs):
            print("checked", result.result(), flush=True)
    print("Passed arithmetic and fixture checks. The response bound remains open.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--section", action="append", choices=SECTIONS)
    main(parser.parse_args())
