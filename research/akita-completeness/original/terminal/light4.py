from cellshape import F, bias

assert __debug__


def truegrid(m):
    v = [
        F(sum((2 * x * x - 683) ** j for x in range(-32, 32)), 64) for j in range(m + 1)
    ]
    a = bias.conv(
        bias.power(v, 32), bias.power([x * 2**j for j, x in enumerate(v)], 96)
    )
    return [x / F(12480) ** i for i, x in enumerate(a)]
