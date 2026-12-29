# The Full estimate without a plane test

Use either Full comparison in shiftcert.md with the same selection, opening and earlier comparison premises and its positive-part convention. Retain only the three spectral tests

    μ≤24,   ‖H‖≤4.5,   ‖H‖_F≤47.

There is no hypothesis on the leading plane projector. The trace estimate D=1463 of shiftcert.md uses only these tests. The joint estimate below exp(−92) still holds. Alternatively normalize by η≥1 as in incidence4.md and shiftcert.md. For that version the incidence index is still 130 and the log allowance is one for either Full comparison. The ordinary Full opening excess is included as in incidence4.md. The result gives no probability for the remaining spectral or earlier comparison requirements.

Use the two-dimensional lattice of dualcert.md but replace the tangent parameter by β=.2461+2/1230. Use a single activity a=.27 throughout the heat estimate, p=a/(1+a), m=.2461. For every x≥0,

    0 ≤ g′ₐ(x) = a sinh(x)/(1+a cosh(x)) ≤ m x.

For x>0 expand m(1+a cosh x)−a sinh(x)/x in y=x². The constant is m(1+a)−a. At positive degree i the coefficient is a((2i+1)m−1)/(2i+1)!. All from degree two on are nonnegative. The degree-nine truncation is convex on y≥0 and its tangent at 6.18 has both coefficients nonnegative, checked exactly. This also upper bounds the derivative with the smaller pinned activity since the derivative increases with activity.

For a site i let F be the scalar envelope summand, including γx² where present, convolved with the centered Gaussian of variance 2tHᵢᵢ. Use F=0 on absent sites. It is even convex and 0≤F′(x)≤βx on x≥0. Indeed the derivative bound before smoothing persists by pairing positive and negative arguments against the translated Gaussian density. With b≥0 and h=F′(b), integrate the upper bound min(βx,h) on [0,b]:

    F(b)−F(0) ≤ β b²/2 − (βb−h)²/(2β).

The same holds for any real b by symmetry. Summing over coordinates, this negative square pays the entire gradient term of heat.md, since Hb=0 and tf/(1−w)≤1/(2β) for f=4.5 and w=2t·.283f. The estimate at zero uses the fourth-power bound in dualcert.md, with Σ Hᵢᵢ²≤47². No mixed fourth moment or exception for special coordinates is needed.

With λ=24, T=.13 and r the lattice site's squared norm divided by two, the new log price before the lattice normalization is the least over the same rounded t,L pairs of

    adj(a) + (p+2/1230)tD + p(1−3p)t²·47²/2
    − L − 324t + [−log(1−w)−w] (47/f)²/2
    − r [1 − 2βTλ/(1+2βλ(T−t))].

The last line combines the tangent and β‖b‖²/2. Use the same tail as shiftcert.md. Run python3 -B plane4.py after shiftcert.py. The rational checks bound the main price below exp(−93.33) in both cases, before the log allowance and the common exceptions.
