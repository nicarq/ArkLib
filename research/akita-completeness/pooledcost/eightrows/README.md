# Charging 208 images with one set of cutoffs

Fix any admitted input and ordinary query before the [ideal shared setup](../../historymass/README.md#experiment). Use the original [73,231-byte proof](../../refs/schedule-catalog.tsv#L94), including its labels, repeated reads, six base-eight slots, masks, points, stops and first successes. Write $H_3$ for reaching L3 and exhausting all 4,096 attempts. The **unrestricted bound of .004 remains open**.

## On one proposal

The [208 assignments](geometry.md) leave 92 of the 300 images. The new [group payment](excess.md) costs at most .000208194 on the reached law. It also pays for the earlier 198 assignments and a family of choices from 150 through 208. With the [proposal tests](tests.md) this gives
$$
 \Pr[H_3\text{ and any test succeeds on the selected proposal}]
 \le \mathbf{.000225837}.
$$
This includes the [earlier 161 tests](../combined/README.md) whose previous bound was .000483687. The following are examples. Any one suffices on a pass.

| Test | Earlier 198 assignments | All 208 assignments |
|---|---:|---:|
| Cutoff in the 135 response inequalities | .230757 | .249926 |
| Largest $T_{4,3000}(Z)$ | 5130 | 5028 |
| Largest $T_{6,0}(Z)$ | 8301 | 8186 |
| Largest $T_{8,0}(Z)$ | 8554 | 8451 |

Here Z uses only the images outside the indicated assignments. To bound the full event, use the same raw earlier proposals with their stops and one common L2 mask tuple. Write F for the [partial payment on a proposal](tests.md#pointwise-tests) and L for the [minimum before the opening point](tests.md#before-drawing-the-point). Then
$$
 \Pr[H_3]\le.000225837+
 \frac{1000421}{995000}\mathbb E_{\rm raw}\min(L,\mathbb E_{\rm point} F).
$$
**.003753712 would suffice** for this expectation, using the unrounded constant. This improves the [earlier .003497259 requirement](../envelopes/proposal.md) while allowing its tests. For instance the eighth norm of the positive part of the signed pre-point column at a uniform column index at most 4043 would suffice with the 198 assignments. The analogous sufficient norm for the 208 assignments is 3731. The two column variables use different sets of remaining images.

## On the reached histories

As a separate option, write R for the sum of signed centered scores of the remaining images, M for the retained integral of the original response moment and $E=\int(R-.200)_+$. The [weighted estimate](means.md) gives these sufficient conditions for the full probability bound of .004.

| Assignments | Remaining images | Sufficient condition |
|---|---:|---|
| 198 | 102 | $M+1.586881 E\le.001464373$ |
| 208 | 92 | $M+1.487439 E\le.001372448$ |

Using the [known M bounds](../activity/README.md), we obtain $\Pr[H_3,\ R\le s]\le.004$ at the following cutoffs. These results allow arbitrary dependence among the active root rows.

| Active rows | s for 102 remaining images | s for 92 remaining images |
|---|---:|---:|
| All 1024 | .297139 | .281972 |
| At least 1001 | .285717 | .270550 |
| At least 977 | .207850 | .192683 |

The two assignment counts give separate bounds on different events. The table makes no assertion about the probability outside either event.

## Checks

[The row count](rowwidths.py) and [low-digit test](rowbounds.py) verify finite parts of the [geometric proof](geometry.md) and [moment calculation](detector.md). [gridtail.py](gridtail.py), [onetest.py](onetest.py) and [basket.py](basket.py) verify the cutoff and excess arithmetic. [menu.py](menu.py) checks the column radii and [weighted_tail.py](weighted_tail.py) checks the two-mean tables. The logs use integers or rational arithmetic for decisions. Only the displayed logarithms in the detector log are approximate.

[WidthRank](../pool/modules/WidthRank.lean), [JointProjection](../pool/modules/JointProjection.lean), [CappedGroups](../pool/modules/CappedGroups.lean) and [ExhaustionMass](../pool/modules/ExhaustionMass.lean) check the projection, common payment and integration inequalities under their stated hypotheses. The application to the actual masks, native words and sampler uses the written arguments. Run `bash pooledcost/check.sh --kernel` from the [research directory](../../README.md) for the source replay, type checks and kernel check.
