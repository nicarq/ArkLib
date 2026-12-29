from fractions import Fraction as F

from shellcross import loss
from shellfit import coeffs, free
from shelltilt import _coefficient, bounds

assert __debug__
rare, s1, s2, s3, moderate = (
    tuple(map(F, row))
    for row in (
        (".005", ".454", ".2525", "3.29023", "2.7661", ".0023783", "5.0655", ".1027"),
        (".007", ".416", ".2386", "3.23887", "2.7585", ".0032797", "5.0453", ".142"),
        (".009", ".382", ".2248", "3.19175", "2.7521", ".0042574", "5.1214", ".184"),
        (".013", ".321", ".1974", "3.10767", "2.742", ".0065354", "5.4705", ".283"),
        (".025", ".176", ".115", "2.909", "2.72", ".0192", "8.352", ".85"),
    )
)
schedule = (s1, s2, s3)


def check():
    source = bounds()
    for record in (rare, *schedule, moderate):
        eps, mu, *args = record
        weights, constant = (
            ((F(".65"), F(".35"), F(0)), F(".175"))
            if record == moderate
            else (coeffs, free)
        )
        value = _coefficient(source, weights, constant, *loss(eps, *args))
        assert value > mu / (1 - mu / 256)
        print(float(eps), float(value))


if __name__ == "__main__":
    check()
