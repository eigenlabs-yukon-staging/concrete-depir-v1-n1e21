K,H=21,898
from collections import Counter,defaultdict
import sys,json
GROUPS=((1,0,8),(3,2,4),(5,6,7))
from math import comb
from operator import or_
from functools import reduce,cache
from fractions import Fraction
TERMS = (
    ((3, 5, 24, 96), 384),
    ((3, 5, 24, 192), 288),
    ((3, 5, 24, 320), 160),
    ((3, 5, 24, 384), 96),
    ((3, 5, 48, 320), 136),
    ((3, 5, 48, 384), 72),
    ((3, 5, 96, 272), 136),
    ((3, 5, 192, 272), 40),
    ((3, 6, 24, 96), 384),
    ((3, 6, 24, 192), 288),
    ((3, 6, 96, 264), 144),
    ((3, 6, 192, 264), 48),
    ((3, 9, 20, 96), 384),
    ((3, 9, 20, 192), 288),
    ((3, 9, 48, 260), 192),
    ((3, 9, 48, 384), 68),
    ((3, 9, 96, 384), 20),
    ((3, 9, 192, 260), 48),
    ((3, 10, 20, 96), 384),
    ((3, 10, 20, 192), 288),
    ((3, 10, 48, 132), 320),
    ((3, 10, 48, 260), 192),
    ((3, 10, 96, 132), 272),
    ((3, 10, 192, 260), 48),
    ((3, 12, 48, 130), 320),
    ((3, 12, 48, 192), 256),
    ((3, 12, 48, 257), 192),
    ((3, 12, 48, 258), 192),
    ((3, 12, 48, 264), 192),
    ((3, 12, 48, 384), 64),
    ((3, 12, 48, 384), 65),
    ((3, 12, 48, 384), 72),
    ((3, 12, 65, 160), 272),
    ((3, 12, 65, 288), 144),
    ((3, 12, 96, 129), 272),
    ((3, 12, 96, 130), 272),
    ((3, 12, 96, 160), 272),
    ((3, 12, 96, 257), 144),
    ((3, 12, 96, 258), 144),
    ((3, 12, 96, 272), 128),
    ((3, 12, 96, 272), 129),
    ((3, 12, 96, 272), 136),
    ((3, 12, 96, 288), 144),
    ((3, 12, 96, 384), 16),
    ((3, 12, 96, 384), 17),
    ((3, 12, 96, 384), 24),
    ((3, 12, 129, 288), 80),
    ((3, 12, 160, 257), 80),
    ((3, 12, 160, 288), 80),
    ((3, 12, 192, 257), 48),
    ((3, 12, 192, 264), 48),
    ((3, 12, 192, 272), 32),
    ((3, 12, 192, 272), 33),
    ((3, 12, 192, 272), 40),
    ((3, 17, 96, 260), 136),
    ((3, 17, 96, 264), 132),
    ((3, 17, 192, 260), 40),
    ((3, 17, 192, 264), 36),
    ((3, 18, 96, 260), 136),
    ((3, 18, 96, 264), 132),
    ((3, 18, 192, 260), 40),
    ((3, 18, 192, 264), 36),
    ((3, 20, 96, 258), 136),
    ((3, 20, 96, 264), 128),
    ((3, 20, 96, 264), 129),
    ((3, 20, 96, 264), 136),
    ((3, 20, 192, 258), 40),
    ((3, 20, 192, 264), 32),
    ((3, 20, 192, 264), 33),
    ((3, 20, 192, 264), 40),
    ((3, 24, 40, 320), 132),
    ((3, 24, 40, 384), 68),
    ((3, 24, 65, 160), 260),
    ((3, 24, 65, 260), 160),
    ((3, 24, 65, 288), 132),
    ((3, 24, 65, 384), 36),
    ((3, 24, 72, 160), 260),
    ((3, 24, 72, 384), 36),
    ((3, 24, 96, 129), 260),
    ((3, 24, 96, 136), 260),
    ((3, 24, 96, 160), 260),
    ((3, 24, 96, 258), 132),
    ((3, 24, 96, 264), 132),
    ((3, 24, 96, 288), 132),
    ((3, 24, 129, 260), 96),
    ((3, 24, 129, 288), 68),
    ((3, 24, 129, 320), 36),
    ((3, 24, 136, 320), 36),
    ((3, 24, 160, 257), 68),
    ((3, 24, 160, 264), 68),
    ((3, 24, 160, 288), 68),
    ((3, 24, 192, 257), 36),
    ((3, 24, 192, 258), 36),
    ((3, 24, 260, 320), 160),
    ((3, 24, 260, 384), 96),
    ((3, 24, 320, 384), 36),
    ((3, 40, 48, 192), 260),
    ((3, 40, 48, 320), 132),
    ((3, 40, 72, 272), 132),
    ((3, 40, 72, 384), 20),
    ((3, 40, 96, 144), 260),
    ((3, 40, 96, 272), 132),
    ((3, 40, 144, 264), 68),
    ((3, 40, 144, 320), 12),
    ((3, 40, 144, 320), 36),
    ((3, 40, 192, 264), 20),
    ((3, 40, 192, 272), 12),
    ((3, 40, 192, 272), 36),
    ((3, 48, 65, 260), 136),
    ((3, 48, 65, 384), 12),
    ((3, 48, 72, 136), 260),
    ((3, 48, 72, 264), 132),
    ((3, 48, 96, 136), 260),
    ((3, 48, 96, 264), 132),
    ((3, 48, 129, 260), 72),
    ((3, 48, 129, 320), 12),
    ((3, 48, 130, 260), 72),
    ((3, 48, 132, 258), 72),
    ((3, 48, 136, 257), 68),
    ((3, 48, 136, 260), 64),
    ((3, 48, 136, 260), 65),
    ((3, 48, 136, 260), 72),
    ((3, 48, 136, 264), 68),
    ((3, 48, 136, 320), 4),
    ((3, 48, 136, 320), 12),
    ((3, 48, 136, 320), 36),
    ((3, 48, 192, 264), 12),
    ((3, 48, 192, 264), 36),
    ((3, 48, 260, 264), 192),
    ((3, 48, 260, 320), 136),
    ((3, 48, 264, 384), 68),
    ((3, 48, 320, 384), 12),
    ((3, 72, 80, 160), 260),
    ((3, 72, 80, 384), 36),
    ((3, 72, 96, 144), 260),
    ((3, 72, 96, 384), 20),
    ((3, 72, 136, 272), 36),
    ((3, 72, 144, 320), 36),
    ((3, 72, 160, 264), 20),
    ((3, 72, 160, 320), 20),
    ((3, 80, 96, 136), 260),
    ((3, 80, 96, 384), 12),
    ((3, 80, 136, 320), 36),
    ((3, 80, 160, 320), 12),
    ((3, 96, 130, 260), 24),
    ((3, 96, 132, 258), 24),
    ((3, 96, 136, 257), 20),
    ((3, 96, 136, 260), 16),
    ((3, 96, 136, 260), 17),
    ((3, 96, 136, 260), 24),
    ((3, 96, 136, 264), 20),
    ((3, 96, 136, 272), 4),
    ((3, 96, 136, 272), 12),
    ((3, 96, 136, 272), 36),
    ((3, 96, 136, 320), 20),
    ((3, 96, 144, 264), 4),
    ((3, 96, 144, 264), 12),
    ((3, 96, 144, 264), 36),
    ((3, 96, 144, 320), 12),
    ((3, 96, 260, 264), 144),
    ((3, 96, 260, 384), 24),
    ((3, 96, 264, 384), 20),
    ((5, 6, 24, 96), 384),
    ((5, 6, 24, 320), 160),
    ((5, 6, 48, 192), 264),
    ((5, 6, 48, 320), 136),
    ((5, 6, 96, 264), 144),
    ((5, 6, 192, 264), 48),
    ((5, 9, 18, 96), 384),
    ((5, 9, 18, 192), 288),
    ((5, 9, 96, 272), 130),
    ((5, 9, 192, 272), 34),
    ((5, 10, 48, 136), 320),
    ((5, 10, 48, 264), 192),
    ((5, 10, 96, 136), 272),
    ((5, 10, 96, 264), 144),
    ((5, 12, 18, 96), 384),
    ((5, 12, 18, 192), 288),
    ((5, 12, 96, 258), 144),
    ((5, 12, 192, 258), 48),
    ((5, 17, 96, 258), 136),
    ((5, 17, 96, 264), 130),
    ((5, 17, 192, 258), 40),
    ((5, 17, 192, 264), 34),
    ((5, 18, 96, 264), 129),
    ((5, 18, 96, 264), 132),
    ((5, 18, 192, 264), 33),
    ((5, 18, 192, 264), 36),
    ((5, 24, 65, 130), 288),
    ((5, 24, 65, 384), 34),
    ((5, 24, 66, 129), 288),
    ((5, 24, 66, 132), 288),
    ((5, 24, 66, 192), 288),
    ((5, 24, 66, 257), 160),
    ((5, 24, 66, 260), 160),
    ((5, 24, 66, 320), 160),
    ((5, 24, 96, 258), 129),
    ((5, 24, 96, 258), 132),
    ((5, 24, 129, 320), 34),
    ((5, 24, 130, 257), 96),
    ((5, 24, 132, 320), 34),
    ((5, 24, 192, 258), 33),
    ((5, 24, 192, 258), 36),
    ((5, 24, 192, 260), 34),
    ((5, 24, 192, 320), 34),
    ((5, 24, 258, 320), 160),
    ((5, 24, 258, 384), 96),
    ((5, 24, 320, 384), 34),
    ((5, 48, 65, 130), 264),
    ((5, 48, 65, 384), 10),
    ((5, 48, 66, 129), 264),
    ((5, 48, 66, 132), 264),
    ((5, 48, 66, 192), 264),
    ((5, 48, 66, 257), 136),
    ((5, 48, 66, 260), 136),
    ((5, 48, 66, 320), 136),
    ((5, 48, 129, 320), 10),
    ((5, 48, 130, 257), 72),
    ((5, 48, 132, 320), 10),
    ((5, 48, 136, 264), 66),
    ((5, 48, 192, 260), 10),
    ((5, 48, 192, 320), 10),
    ((5, 48, 258, 264), 192),
    ((5, 48, 258, 320), 136),
    ((5, 48, 264, 384), 66),
    ((5, 48, 320, 384), 10),
    ((5, 96, 136, 264), 18),
    ((5, 96, 258, 264), 144),
    ((5, 96, 258, 384), 24),
    ((5, 96, 264, 384), 18),
    ((6, 9, 48, 130), 320),
    ((6, 9, 48, 136), 320),
    ((6, 9, 48, 257), 192),
    ((6, 9, 48, 258), 192),
    ((6, 9, 48, 384), 65),
    ((6, 9, 48, 384), 72),
    ((6, 9, 96, 130), 272),
    ((6, 9, 96, 136), 272),
    ((6, 9, 96, 258), 144),
    ((6, 9, 96, 264), 144),
    ((6, 9, 96, 272), 129),
    ((6, 9, 96, 272), 136),
    ((6, 9, 96, 384), 17),
    ((6, 9, 96, 384), 24),
    ((6, 9, 192, 257), 48),
    ((6, 9, 192, 264), 48),
    ((6, 9, 192, 272), 33),
    ((6, 9, 192, 272), 40),
    ((6, 10, 17, 96), 384),
    ((6, 10, 17, 192), 288),
    ((6, 10, 48, 129), 320),
    ((6, 10, 48, 257), 192),
    ((6, 10, 96, 129), 272),
    ((6, 10, 192, 257), 48),
    ((6, 12, 17, 96), 384),
    ((6, 12, 17, 192), 288),
    ((6, 12, 96, 257), 144),
    ((6, 12, 192, 257), 48),
    ((6, 17, 33, 320), 136),
    ((6, 17, 33, 384), 72),
    ((6, 17, 65, 288), 136),
    ((6, 17, 65, 384), 40),
    ((6, 17, 96, 258), 136),
    ((6, 17, 96, 264), 128),
    ((6, 17, 96, 264), 132),
    ((6, 17, 96, 264), 136),
    ((6, 17, 129, 288), 72),
    ((6, 17, 129, 320), 40),
    ((6, 17, 192, 258), 40),
    ((6, 17, 192, 264), 32),
    ((6, 17, 192, 264), 36),
    ((6, 17, 192, 264), 40),
    ((6, 18, 96, 257), 136),
    ((6, 18, 96, 264), 129),
    ((6, 18, 192, 257), 40),
    ((6, 18, 192, 264), 33),
    ((6, 24, 40, 320), 129),
    ((6, 24, 40, 384), 65),
    ((6, 24, 65, 129), 288),
    ((6, 24, 65, 132), 288),
    ((6, 24, 65, 192), 288),
    ((6, 24, 65, 257), 160),
    ((6, 24, 65, 260), 160),
    ((6, 24, 65, 320), 160),
    ((6, 24, 72, 160), 257),
    ((6, 24, 72, 384), 33),
    ((6, 24, 96, 136), 257),
    ((6, 24, 96, 257), 128),
    ((6, 24, 96, 257), 129),
    ((6, 24, 96, 257), 132),
    ((6, 24, 96, 258), 129),
    ((6, 24, 96, 264), 129),
    ((6, 24, 129, 257), 96),
    ((6, 24, 132, 320), 33),
    ((6, 24, 136, 320), 33),
    ((6, 24, 160, 264), 65),
    ((6, 24, 192, 257), 32),
    ((6, 24, 192, 257), 33),
    ((6, 24, 192, 257), 36),
    ((6, 24, 192, 258), 33),
    ((6, 24, 192, 260), 33),
    ((6, 24, 192, 320), 33),
    ((6, 33, 48, 192), 264),
    ((6, 33, 48, 320), 136),
    ((6, 33, 65, 144), 264),
    ((6, 33, 65, 384), 24),
    ((6, 33, 80, 129), 264),
    ((6, 33, 80, 144), 264),
    ((6, 33, 80, 160), 264),
    ((6, 33, 80, 192), 264),
    ((6, 33, 80, 257), 136),
    ((6, 33, 80, 272), 136),
    ((6, 33, 80, 288), 136),
    ((6, 33, 80, 320), 136),
    ((6, 33, 129, 320), 24),
    ((6, 33, 144, 257), 72),
    ((6, 33, 144, 272), 72),
    ((6, 33, 160, 320), 24),
    ((6, 33, 192, 288), 24),
    ((6, 33, 192, 320), 24),
    ((6, 40, 48, 192), 257),
    ((6, 40, 48, 320), 129),
    ((6, 40, 72, 272), 129),
    ((6, 40, 72, 384), 17),
    ((6, 40, 96, 144), 257),
    ((6, 40, 96, 272), 129),
    ((6, 40, 144, 264), 65),
    ((6, 40, 144, 320), 9),
    ((6, 40, 144, 320), 33),
    ((6, 40, 192, 264), 17),
    ((6, 40, 192, 272), 9),
    ((6, 40, 192, 272), 33),
    ((6, 48, 65, 132), 264),
    ((6, 48, 65, 144), 264),
    ((6, 48, 65, 160), 264),
    ((6, 48, 65, 260), 136),
    ((6, 48, 65, 272), 136),
    ((6, 48, 65, 288), 136),
    ((6, 48, 72, 136), 257),
    ((6, 48, 72, 264), 129),
    ((6, 48, 80, 129), 264),
    ((6, 48, 80, 257), 136),
    ((6, 48, 96, 136), 257),
    ((6, 48, 96, 264), 129),
    ((6, 48, 129, 258), 72),
    ((6, 48, 129, 272), 72),
    ((6, 48, 130, 257), 72),
    ((6, 48, 132, 320), 9),
    ((6, 48, 136, 257), 65),
    ((6, 48, 136, 257), 72),
    ((6, 48, 136, 320), 1),
    ((6, 48, 136, 320), 9),
    ((6, 48, 136, 320), 33),
    ((6, 48, 144, 257), 72),
    ((6, 48, 160, 320), 9),
    ((6, 48, 192, 257), 8),
    ((6, 48, 192, 260), 9),
    ((6, 48, 192, 264), 9),
    ((6, 48, 192, 264), 33),
    ((6, 48, 192, 288), 9),
    ((6, 65, 80, 288), 136),
    ((6, 65, 80, 384), 40),
    ((6, 65, 96, 144), 264),
    ((6, 65, 96, 384), 24),
    ((6, 65, 129, 288), 24),
    ((6, 65, 144, 257), 40),
    ((6, 65, 144, 272), 40),
    ((6, 65, 144, 320), 40),
    ((6, 65, 160, 288), 24),
    ((6, 65, 192, 288), 24),
    ((6, 72, 80, 160), 257),
    ((6, 72, 80, 384), 33),
    ((6, 72, 96, 144), 257),
    ((6, 72, 96, 384), 17),
    ((6, 72, 136, 272), 33),
    ((6, 72, 144, 320), 33),
    ((6, 72, 160, 264), 17),
    ((6, 72, 160, 320), 17),
    ((6, 80, 96, 129), 264),
    ((6, 80, 96, 136), 257),
    ((6, 80, 129, 257), 40),
    ((6, 80, 129, 272), 40),
    ((6, 80, 129, 320), 40),
    ((6, 80, 136, 320), 33),
    ((6, 80, 144, 257), 40),
    ((6, 80, 160, 288), 9),
    ((6, 80, 160, 320), 9),
    ((6, 80, 192, 288), 9),
    ((6, 96, 129, 258), 24),
    ((6, 96, 129, 320), 24),
    ((6, 96, 130, 257), 24),
    ((6, 96, 136, 257), 17),
    ((6, 96, 136, 257), 24),
    ((6, 96, 136, 272), 1),
    ((6, 96, 136, 272), 9),
    ((6, 96, 136, 272), 33),
    ((6, 96, 136, 320), 17),
    ((6, 96, 144, 264), 1),
    ((6, 96, 144, 264), 9),
    ((6, 96, 144, 264), 33),
    ((9, 10, 48, 132), 320),
    ((9, 10, 48, 384), 68),
    ((9, 10, 96, 132), 272),
    ((9, 10, 96, 384), 20),
    ((9, 12, 96, 258), 144),
    ((9, 12, 96, 272), 130),
    ((9, 12, 192, 258), 48),
    ((9, 12, 192, 272), 34),
    ((9, 17, 96, 258), 132),
    ((9, 17, 96, 260), 130),
    ((9, 17, 192, 258), 36),
    ((9, 17, 192, 260), 34),
    ((9, 18, 96, 257), 132),
    ((9, 18, 192, 257), 36),
    ((9, 20, 96, 258), 129),
    ((9, 20, 96, 258), 136),
    ((9, 20, 96, 264), 130),
    ((9, 20, 192, 258), 33),
    ((9, 20, 192, 258), 40),
    ((9, 20, 192, 264), 34),
    ((9, 48, 130, 257), 68),
    ((9, 48, 130, 258), 68),
    ((9, 48, 130, 260), 65),
    ((9, 48, 130, 260), 72),
    ((9, 48, 130, 264), 68),
    ((9, 48, 132, 264), 66),
    ((9, 48, 136, 260), 66),
    ((9, 48, 258, 260), 192),
    ((9, 48, 258, 384), 68),
    ((9, 48, 260, 384), 66),
    ((9, 96, 130, 257), 20),
    ((9, 96, 130, 258), 20),
    ((9, 96, 130, 260), 17),
    ((9, 96, 130, 260), 24),
    ((9, 96, 130, 264), 20),
    ((9, 96, 132, 264), 18),
    ((9, 96, 136, 260), 18),
    ((9, 96, 258, 260), 144),
    ((9, 96, 258, 384), 20),
    ((9, 96, 260, 384), 18),
    ((10, 12, 48, 257), 192),
    ((10, 12, 48, 384), 65),
    ((10, 12, 96, 257), 144),
    ((10, 12, 96, 384), 17),
    ((10, 17, 96, 258), 132),
    ((10, 17, 192, 258), 36),
    ((10, 18, 96, 257), 132),
    ((10, 18, 96, 260), 129),
    ((10, 18, 192, 257), 36),
    ((10, 18, 192, 260), 33),
    ((10, 20, 96, 258), 129),
    ((10, 20, 192, 258), 33),
    ((10, 48, 129, 258), 68),
    ((10, 48, 130, 257), 68),
    ((10, 48, 130, 260), 65),
    ((10, 48, 132, 258), 65),
    ((10, 48, 132, 264), 65),
    ((10, 48, 136, 257), 68),
    ((10, 96, 129, 258), 20),
    ((10, 96, 130, 257), 20),
    ((10, 96, 130, 260), 17),
    ((10, 96, 132, 258), 17),
    ((10, 96, 132, 264), 17),
    ((10, 96, 136, 257), 20),
    ((12, 17, 33, 320), 130),
    ((12, 17, 33, 384), 66),
    ((12, 17, 65, 288), 130),
    ((12, 17, 65, 384), 34),
    ((12, 17, 96, 258), 132),
    ((12, 17, 96, 258), 136),
    ((12, 17, 96, 264), 130),
    ((12, 17, 129, 288), 66),
    ((12, 17, 129, 320), 34),
    ((12, 17, 192, 258), 36),
    ((12, 17, 192, 258), 40),
    ((12, 17, 192, 264), 34),
    ((12, 18, 96, 257), 128),
    ((12, 18, 96, 257), 129),
    ((12, 18, 96, 257), 132),
    ((12, 18, 192, 257), 32),
    ((12, 18, 192, 257), 33),
    ((12, 18, 192, 257), 36),
    ((12, 33, 48, 192), 258),
    ((12, 33, 48, 320), 130),
    ((12, 33, 65, 144), 258),
    ((12, 33, 65, 384), 18),
    ((12, 33, 66, 130), 272),
    ((12, 33, 66, 192), 272),
    ((12, 33, 66, 258), 144),
    ((12, 33, 66, 320), 144),
    ((12, 33, 80, 129), 258),
    ((12, 33, 80, 144), 258),
    ((12, 33, 80, 160), 258),
    ((12, 33, 80, 192), 258),
    ((12, 33, 80, 257), 130),
    ((12, 33, 80, 272), 130),
    ((12, 33, 80, 288), 130),
    ((12, 33, 80, 320), 130),
    ((12, 33, 129, 320), 18),
    ((12, 33, 130, 258), 80),
    ((12, 33, 144, 257), 66),
    ((12, 33, 144, 272), 66),
    ((12, 33, 160, 320), 18),
    ((12, 33, 192, 288), 18),
    ((12, 34, 65, 129), 272),
    ((12, 34, 65, 130), 272),
    ((12, 34, 65, 160), 272),
    ((12, 34, 65, 192), 272),
    ((12, 34, 65, 257), 144),
    ((12, 34, 65, 258), 144),
    ((12, 34, 65, 288), 144),
    ((12, 34, 65, 320), 144),
    ((12, 34, 66, 129), 272),
    ((12, 34, 66, 257), 144),
    ((12, 34, 96, 129), 272),
    ((12, 34, 96, 257), 144),
    ((12, 34, 129, 257), 80),
    ((12, 34, 129, 258), 80),
    ((12, 34, 129, 288), 80),
    ((12, 34, 130, 257), 80),
    ((12, 34, 160, 257), 80),
    ((12, 34, 192, 320), 17),
    ((12, 48, 65, 129), 258),
    ((12, 48, 65, 144), 258),
    ((12, 48, 65, 160), 258),
    ((12, 48, 65, 192), 258),
    ((12, 48, 65, 257), 130),
    ((12, 48, 65, 272), 130),
    ((12, 48, 65, 288), 130),
    ((12, 48, 65, 320), 130),
    ((12, 48, 80, 129), 258),
    ((12, 48, 80, 257), 130),
    ((12, 48, 129, 257), 66),
    ((12, 48, 129, 272), 66),
    ((12, 48, 130, 257), 64),
    ((12, 48, 130, 257), 65),
    ((12, 48, 130, 257), 72),
    ((12, 48, 130, 258), 65),
    ((12, 48, 130, 264), 65),
    ((12, 48, 144, 257), 66),
    ((12, 48, 160, 320), 3),
    ((12, 48, 192, 257), 2),
    ((12, 48, 192, 288), 3),
    ((12, 48, 192, 320), 3),
    ((12, 65, 66, 160), 272),
    ((12, 65, 66, 288), 144),
    ((12, 65, 80, 288), 130),
    ((12, 65, 80, 384), 34),
    ((12, 65, 96, 144), 258),
    ((12, 65, 96, 384), 18),
    ((12, 65, 130, 258), 48),
    ((12, 65, 144, 257), 34),
    ((12, 65, 144, 272), 34),
    ((12, 65, 144, 320), 34),
    ((12, 65, 160, 257), 18),
    ((12, 65, 160, 320), 18),
    ((12, 66, 129, 258), 48),
    ((12, 66, 130, 257), 48),
    ((12, 66, 160, 320), 17),
    ((12, 66, 192, 288), 17),
    ((12, 80, 96, 129), 258),
    ((12, 80, 96, 384), 3),
    ((12, 80, 129, 257), 34),
    ((12, 80, 129, 272), 34),
    ((12, 80, 129, 320), 34),
    ((12, 80, 144, 257), 34),
    ((12, 80, 160, 288), 3),
    ((12, 80, 192, 288), 3),
    ((12, 96, 129, 257), 18),
    ((12, 96, 129, 288), 18),
    ((12, 96, 129, 320), 18),
    ((12, 96, 130, 257), 16),
    ((12, 96, 130, 257), 17),
    ((12, 96, 130, 257), 24),
    ((12, 96, 130, 258), 17),
    ((12, 96, 130, 264), 17),
    ((12, 96, 144, 320), 3),
    ((12, 96, 160, 257), 18),
    ((24, 33, 66, 130), 260),
    ((24, 33, 66, 192), 260),
    ((24, 33, 66, 258), 132),
    ((24, 33, 66, 320), 132),
    ((24, 33, 130, 258), 68),
    ((24, 33, 192, 320), 6),
    ((24, 34, 65, 129), 260),
    ((24, 34, 65, 130), 260),
    ((24, 34, 65, 160), 260),
    ((24, 34, 65, 192), 260),
    ((24, 34, 65, 257), 132),
    ((24, 34, 65, 258), 132),
    ((24, 34, 65, 288), 132),
    ((24, 34, 65, 320), 132),
    ((24, 34, 66, 129), 260),
    ((24, 34, 66, 257), 132),
    ((24, 34, 96, 129), 260),
    ((24, 34, 96, 257), 132),
    ((24, 34, 129, 257), 68),
    ((24, 34, 129, 258), 68),
    ((24, 34, 129, 288), 68),
    ((24, 34, 130, 257), 68),
    ((24, 34, 160, 257), 68),
    ((24, 34, 192, 320), 5),
    ((24, 65, 66, 160), 260),
    ((24, 65, 66, 260), 160),
    ((24, 65, 66, 288), 132),
    ((24, 65, 66, 384), 36),
    ((24, 65, 68, 130), 288),
    ((24, 65, 68, 384), 34),
    ((24, 65, 129, 260), 34),
    ((24, 65, 129, 288), 6),
    ((24, 65, 130, 257), 36),
    ((24, 65, 130, 258), 36),
    ((24, 65, 130, 320), 36),
    ((24, 65, 132, 260), 34),
    ((24, 65, 160, 257), 6),
    ((24, 65, 160, 288), 6),
    ((24, 65, 160, 320), 6),
    ((24, 65, 192, 260), 34),
    ((24, 65, 192, 288), 6),
    ((24, 65, 258, 260), 160),
    ((24, 65, 258, 384), 36),
    ((24, 65, 260, 384), 34),
    ((24, 66, 68, 129), 288),
    ((24, 66, 68, 384), 33),
    ((24, 66, 129, 257), 36),
    ((24, 66, 129, 258), 36),
    ((24, 66, 129, 320), 36),
    ((24, 66, 130, 257), 36),
    ((24, 66, 132, 260), 33),
    ((24, 66, 160, 320), 5),
    ((24, 66, 192, 260), 33),
    ((24, 66, 192, 288), 5),
    ((24, 68, 129, 320), 34),
    ((24, 68, 130, 320), 33),
    ((24, 96, 129, 257), 6),
    ((24, 96, 129, 288), 6),
    ((24, 96, 160, 257), 6),
    ((24, 129, 258, 260), 96),
    ((24, 129, 258, 320), 36),
    ((24, 129, 260, 320), 34),
    ((48, 65, 66, 260), 136),
    ((48, 65, 66, 384), 12),
    ((48, 65, 68, 130), 264),
    ((48, 65, 68, 384), 10),
    ((48, 65, 129, 260), 10),
    ((48, 65, 130, 257), 12),
    ((48, 65, 130, 320), 12),
    ((48, 65, 132, 260), 10),
    ((48, 65, 192, 260), 10),
    ((48, 65, 258, 260), 136),
    ((48, 65, 258, 384), 12),
    ((48, 65, 260, 384), 10),
    ((48, 66, 68, 129), 264),
    ((48, 66, 68, 384), 9),
    ((48, 66, 129, 257), 12),
    ((48, 66, 129, 320), 12),
    ((48, 66, 132, 260), 9),
    ((48, 66, 192, 260), 9),
    ((48, 68, 129, 320), 10),
    ((48, 68, 130, 320), 9),
    ((48, 129, 258, 264), 68),
    ((48, 129, 258, 320), 12),
    ((48, 129, 260, 264), 66),
    ((48, 129, 260, 320), 10),
    ((96, 129, 258, 260), 24),
    ((96, 129, 258, 264), 20),
    ((96, 129, 260, 264), 18),
)

B=32768
def schedule():
 dest=defaultdict(list)
 for r,a in TERMS:dest[r].append(a)
 first={3<<i for i in range(7)}
 rows={}
 for r,A in dest.items():
  free={x for x in r if not x&reduce(or_,set(r)-{x},reduce(or_,A))}
  f=min(free&first);g=min(free-{f})
  rows[f,g,*sorted(set(r)-{f,g})]=A
 return rows
def routing():
 rows=schedule()
 heads={frozenset(z[:2]) for z in rows}
 late={frozenset(z[2:]) for z in rows}-heads
 cubic={}
 for f,g,a,b in rows:
  if frozenset((a,b)) not in heads:continue
  for x in [a,b]:
   key=frozenset((f,g,x))
   if key not in cubic:
    cubic[key]=(f,g,x);break
  else:raise AssertionError
  assert all(frozenset(pair) not in late for pair in combinations(key,2))
 assert len(cubic)==25
 for f,g in {z[:2] for z in rows}:
  common=set.intersection(*(set(z[2:]) for z in rows if z[:2]==(f,g)))
  for x in common:assert cubic.get(frozenset((f,g,x)),(f,g,x))==(f,g,x)
 assert all(not set.intersection(*(set(z[1:]) for z in rows if z[0]==f)) for f in {r[0] for r in rows})
 return cubic,late
def stages(h):
 rows=schedule()
 heads={(f,g) for f,g,l,r in rows}
 assert len(heads)==len({frozenset(t) for t in heads})==94 and len(rows)==601
 bill=Counter()
 for f,g,x in routing()[0].values():bill[f|g]+=1
 for f,g in heads:bill[f]+=2;bill[f|g]-=1
 for f in {f for f,g in heads}:bill[f]-=1
 for (f,g,l,r),A in rows.items():bill[f|g]+=1+len(A)
 P=projection(h)
 return sum(k*P[d] for d,k in bill.items())-comb(h,2)-h
def cells(h):
 groups=Counter();columns=Counter()
 for m in range(3,h-5):
  e=h-m-1
  for i in range(m-2):
   v=(m-1-i)//2;s=m-1-v
   for p in (1,3,5):
    groups[p,s]+=v*(e-4 if p==3 else e)
    columns[p,s]+=v*comb(e,5)
 for i in range(6,h-2):
  s=(h-1-i)//2
  columns[7,s]+=comb(i,7)+(h-i)//2*comb(i,6)
  groups[7,s]+=1
 for t in (1,3,5,7):assert sum(s*n for (p,s),n in columns.items() if p==t)==comb(h,9)
 result={k:(n,min(n,groups[k]+(n-min(n,groups[k]))//B)) for k,n in columns.items()}
 n,j=result[7,1]
 assert j<n
 result[7,1]=n,j+1
 return result
def T(s,k):
 d,r=divmod(s,k);return (k+r)<<d
def layout(C,cap):
 cuts={};up=[];S=0
 for (p,s),(n,j) in C.items():
  z=(s+9)//10;cuts[p,s]=z
  S+=j*T(s,z)
  for i in range(z,(s+13)//14,-1):
   d=j*(T(s,i-1)-T(s,i));v=(n+j*B)*(1 if p==7 else 2)
   up.append((Fraction(v,d),i,p,s,d))
 assert S*B<=cap
 for val,i,p,s,d in sorted(up,reverse=True):
  if cuts[p,s]==i and (S+d)*B<=cap:
   S+=d;cuts[p,s]-=1
 U=R=GP=0
 for (p,s),(n,j) in C.items():
  k=cuts[p,s]
  m=1 if p==7 else 2
  U+=m*n*k;R+=m*j*k;GP+=n*(T(s,k)-k-s)
 return (S-1)*B+1,R,U,GP

from itertools import combinations,product,chain
def three(x):
 a,b,c=x
 if b%2==c%2:return a,b,c
 if a%2==c%2:return b,a,c
 return c,a,b
def label(w):
 seq=[0]*9
 for i,(a,b,c) in enumerate(GROUPS):
  seq[a],seq[b],seq[c]=three(w[3*i:3*i+3])
 return seq
def patterns():
 # Each parity word uses smallest strictly increasing labels starting at zero.
 rear={tuple(sorted(x)) for x in routing()[1]}
 out=defaultdict(set)
 for word in product(range(2),repeat=9):
  w=[];last=-1
  for r in word:
   last+=1+(last%2==r);w.append(last)
  roles=label(w)
  for pair in rear:
   u,v=map(lambda z:sorted(roles[i] for i in range(9) if z>>i&1),pair)
   a=sorted(set(u+v));idx=tuple(w.index(x) for x in a)
   sig=tuple(sorted(tuple(a.index(x) for x in b) for b in [u,v]))
   gaps=[a[0]]+[y-x-1 for x,y in zip(a,a[1:])]+[w[-1]-a[-1]]
   out[sig,tuple(x%2 for x in a)].add(tuple(gaps))
 return out
@cache
def product_poly():
 poly=Counter()
 for (sig,par),vectors in patterns().items():
  minimal=[];weights={}
  for v in sorted(vectors,key=sum):
   if any(all(i<=j for i,j in zip(u,v)) for u in minimal):continue
   minimal.append(v)
   for u,c in list(weights.items()):
    z=tuple(map(max,u,v))
    weights[z]=weights.get(z,0)-c
   weights[v]=weights.get(v,0)+1
   weights={k:c for k,c in weights.items() if c}
  for w,c in weights.items():poly[len(par),sum(w)]+=c
 return poly
def products(h):
 return sum(c*comb((h-k-d)//2+k,k) for (k,d),c in product_poly().items() if h>=k+d)
from collections import Counter
from math import comb
P=(1<<61)-1
def build(h,k=9,mode=2):
 nodes=[]
 cfg=[{0:((),None)}]+[{} for i in range(k)]
 for m in range(h):
  up=[cfg[0]]
  for j in range(1,k+1):
   A,B=cfg[j],cfg[j-1]
   carry=None;D={};i=0
   while i<=max(max(A,default=-1),max(B,default=-1)) or carry:
    S=[]
    if i in A:S.append(A[i])
    if i in B:S.append(((m,)+B[i][0],B[i][1]))
    if carry:S.append(carry)
    if len(S)%2:D[i]=S.pop(mode if len(S)==3 else 0)
    if S:
     nodes.append((i+1,*S));carry=((),len(nodes)-1)
    else:carry=None
    i+=1
   up.append(D)
  cfg=up
 return nodes,cfg[k]
def inputmap(n):
 r=n.bit_length()-1;q=n-(1<<r)
 def rec(a,i):
  if a>=q:return i
  if a+(1<<i)<=q:return (r,i,i)
  return (i-1,rec(a,i-1),rec(a+(1<<(i-1)),i-1))
 return rec(0,r)
def match(slots,root,nodes):
 bag={b:[x] for b,x in root.items()}
 K=Counter()
 def collect(z):
  if type(z) is int:K[z]+=1
  else:collect(z[1]);collect(z[2])
 collect(slots)
 use={}
 for i in range(max(K.keys()|bag.keys()),-1,-1):
  B=bag.get(i,[]);use[i]=[]
  while B and K[i]:
   use[i].append(B.pop());K[i]-=1
  if i:
   K[i-1]+=2*K[i]
   for t,j in B:
    m,x,y=nodes[j];assert m==i
    for a,b in (x,y):bag.setdefault(i-1,[]).append((t+a,b))
  else:assert not B and not K[i]
 def get(z):
  if type(z) is int:
   if use[z]:return use[z].pop()
   z=(z-1,z-1,z-1)
  return (z[0],get(z[1]),get(z[2]))
 return get(slots)
@cache
def route_check(h,k=9,test=False):
 mode=2
 seed=95
 def shuffle(w):
  nonlocal seed
  for i in range(len(w)-1,0,-1):
   seed=(1664525*seed+1013904223)%(1<<32)
   a=seed%(i+1)
   w[a],w[i]=w[i],w[a]
 N=comb(h,k);M=comb(h-2,k-2)
 nodes,root=build(h,k,mode)
 route=match(inputmap(N),root,nodes)
 powers=[pow(37,73*i+59,P) for i in range(N.bit_length())]
 slots=[[] for j in nodes];E=[[] for _ in range(h)]
 sig=[1];size=[N];ops=[(0,0,0)]
 table={1:0}
 stats=Counter()
 def gate(op,a,b,m,s):
  j=len(sig);ops.append((op,a,b));sig.append(s);size.append(m)
  if s in table:stats['duplicate',op]+=1
  if (1-s)%P in table and j>2:stats['opposite',op]+=1
  table[s]=j
  return j
 def send(pair,j):
  t,b=pair
  for l in t:E[l].append(j)
  if b is not None:slots[b].append(j)
 def split(j,i,t):
  z=sig[j]*powers[i]%P
  return gate(-2-i,j,0,size[j]-t,(sig[j]-z)%P),gate(2+i,j,0,t,z)
 def volume(p):
  if len(p)==2:return (1<<nodes[p[1]][0]) if p[1]!=None else 1
  return volume(p[1])+volume(p[2])
 top=0
 def go(p,j):
  nonlocal top
  if len(p)==2:send(p,j);return
  i,a,b=p
  u,v=split(j,i,volume(b))
  if i==len(powers)-1:top+=sig[v]
  go(a,u);go(b,v)
 go(route,0)
 inputs=powers[:-1]+[top%P]
 def contained(w,v):
  todo=list(w);seen=set()
  while todo:
   a=todo.pop()
   if a==v or a in seen:continue
   if a<v:return False
   seen.add(a);op,b,c=ops[a]
   todo.append(b)
   if op==1:todo.append(c)
  return True
 def fold(w,label=False):
  if len(w)==1:return w[0]
  s=sum(sig[e] for e in w)%P
  if s in table:
   v=table[s]
   assert size[v]==sum(size[e] for e in w)
   assert contained(w,v),(v,ops[v],len(w),label)
   stats['skip',label]+=1
   return v
  if label:shuffle(w)
  for attempts in range(64):
   t=0;err=False
   for i,j in enumerate(w):
    t=(t+sig[j])%P
    if i and (t in table or (1-t)%P in table):err=True;break
   if not err:break
   shuffle(w)
  else:stats['badprefix']+=1
  j=w[0]
  for i in w[1:]:j=gate(1,j,i,size[j]+size[i],(sig[j]+sig[i])%P)
  return j
 for i in range(len(nodes)-1,-1,-1):
  if not slots[i]:continue
  d,a,b=nodes[i];u,v=split(fold(slots[i]),d-1,sum(size[z] for z in slots[i])//2)
  send(a,u);send(b,v)
 if not test:del slots,nodes
 cut=len(ops)
 labels=[fold(L,True) for L in E]
 assert all(size[j]==comb(h-1,k-1) for j in labels)
 assert all(key==('skip',False) for key in stats),stats
 assert len(table)==len(ops)
 for i,t in enumerate(inputs):
  for z in (t,(1-t)%P):
   assert z not in table or table[z] in (1,2) and i==len(inputs)-2
 assert min(size[1:])>0 and max(size[1:])<N
 assert all(t!=M and t!=N-M for t in size)
 for i in range(N.bit_length()):
  t=(N>>(i+1))*(1<<i)+max(0,N%(2<<i)-(1<<i))
  assert M not in (t,N-t)
 del table,sig
 obs=[0]*cut;secure=bytearray(cut)
 for t,L in enumerate(E):
  for w in L:
   assert not obs[w]>>t&1
   obs[w]|=1<<t;secure[w]=1
 def transfer(u,v,x):
  if obs[u]&v:stats['overlap']+=1
  obs[u]|=v; secure[u]|=x
 j=cut-1
 while j>2:
  op,a,b=ops[j]
  if op==1:
   transfer(a,obs[j],secure[j]);transfer(b,obs[j],secure[j])
  else:
   assert op>1 and ops[j-1]==(-op,a,0)
   transfer(a,obs[j]|obs[j-1],secure[j]&secure[j-1]);j-=1
  j-=1
 assert not stats['overlap']
 assert all(secure[3:]) and all(obs[3:])
 if test:exhaust(h,k,N,ops,labels,route,nodes)
 return len(ops)-3,stats['skip',False]
def exhaust(h,k,n,ops,labels,route,nodes):
 # Independently list labels by expanding the formal rank map.
 output=[None]*n
 def emit(x,j,chosen):
  if j is None:
   assert output[x] is None and len(set(chosen))==len(chosen)==k
   output[x]=sum(1<<i for i in chosen);return
  d,a,b=nodes[j]
  emit(x,a[1],chosen+a[0])
  emit(x+(1<<(d-1)),b[1],chosen+b[0])
 def walk(p,x):
  if len(p)==2:emit(x,p[1],p[0]);return
  i,a,b=p;walk(a,x);walk(b,x+(1<<i))
 walk(route,0)
 assert len(set(output))==n and None not in output
 # Simulate all valid indices as packed truth vectors.
 mask=(1<<n)-1
 bits=[sum(1<<j for j in range(n) if j>>i&1) for i in range(n.bit_length())]
 V=[mask]
 for op,a,b in ops[1:]:
  if op==1:y=V[a]^V[b]
  else:y=V[a]&(bits[abs(op)-2]^(mask if op<0 else 0))
  V.append(y)
 for i,z in enumerate(labels):
  assert V[z]==sum(1<<j for j,v in enumerate(output) if v>>i&1)
def patterns_for(masks):
 allv=defaultdict(set)
 for word in product(range(2),repeat=9):
  w=[];last=-1
  for r in word:
   last+=1+(last%2==r);w.append(last)
  roles=label(w)
  for z in masks:
   a=sorted(roles[i] for i in range(9) if not z>>i&1)
   sig=tuple(roles.index(x) for x in a)
   gaps=[a[0]]+[y-x-1 for x,y in zip(a,a[1:])]+[w[-1]-a[-1]]
   allv[(z,sig,tuple(x%2 for x in a))].add(tuple(gaps))
 return allv
def count(s):
 v=Counter()
 for (z,sig,pa),vectors in s.items():
  wts={}
  for v0 in sorted(vectors,key=sum):
   for k,c in list(wts.items()):
    u=tuple(map(max,k,v0))
    wts[u]=wts.get(u,0)-c
   wts[v0]=wts.get(v0,0)+1
   wts={k:c for k,c in wts.items() if c}
  for k,c in wts.items():v[z,len(pa),sum(k)]+=c
 return v

@cache
def projection(h):
 masks={f for f,g,a,b in schedule()}|{f|g for f,g,a,b in schedule()}
 p=Counter()
 for (z,k,d),c in count(patterns_for(masks)).items():
  if h>=k+d:p[z]+=c*comb((h-k-d)//2+k,k)
 return p
def algebra():
 rr=schedule()
 labels=sorted({a for r,a in TERMS})
 pairs=[x for x in range(512) if x.bit_count()==2]
 assert len(labels)==45 and len(set(TERMS))==len(TERMS)==667
 assert set.union(*(set(q) for q in rr))==set(pairs)-{36}
 assert all(a.bit_count()<=2 and a for a in labels)
 assert all(any(A==[e] for A in rr.values()) for e in pairs)
 poly=set();vals=defaultdict(lambda:[0]*45)
 for r,a in TERMS:
  assert len(set(r))==len(r)==4
  for subset in range(15):
   t=tuple(x for i,x in enumerate(r) if subset>>i&1)
   m=reduce(or_,set(r)-set(t))
   poly.symmetric_difference_update([(t,m|a)])
   vals[t][labels.index(a)]^=1<<m
 assert poly=={((),511)}
 # Concatenated blocks of 512 lambda coefficients, one block per y monomial.
 D=[0]*45;G=[0]*45
 for i,v in enumerate(vals.values()):
  for j,x in enumerate(v):
   z=0;D[j]|=x<<(512*i)
   while x:
    m=x&-x;x-=m;z^=1<<((m.bit_length()-1)|labels[j])
   G[j]|=z<<(512*i)
 def rank(A):
  d={}
  for x in A:
   while x:
    j=x.bit_length()
    if j not in d:d[j]=x;break
    x^=d[j]
  return len(d)
 assert rank(D+G)==90
 width=512*len(vals)
 ones=(1<<width)-1
 M=[ones//((1<<(2*b))-1)*((1<<b)-1) for b in [1<<j for j in range(9)]]
 for j,k in enumerate(labels):
  def sub(x):
   for t in range(9):
    if k>>t&1:x=(x^(x>>(1<<t)))&M[t]
   return x
  C=list(map(sub,D));V=list(map(sub,G))
  assert C[j] and C.count(C[j])==1 and rank(V)==45
 return len(vals)
def tiny(h):
 rows=schedule()
 masks={f for f,g,a,b in rows}|{f|g for f,g,a,b in rows}
 proj={m:set() for m in masks};q=set()
 cols={i:defaultdict(list) for i in [1,3,5,7]}
 rear=[tuple(sorted(x)) for x in routing()[1]]
 for d in combinations(range(h),9):
  v=tuple(label(d))
  for i in cols:cols[i][v[:i]+v[i+1:]].append(v[i])
  for m in masks:proj[m].add(tuple(x for j,x in enumerate(v) if not m>>j&1))
  wires={a:tuple(sorted(v[i] for i in range(9) if a>>i&1)) for a in range(512) if a.bit_count()==2}
  for a,b in rear:q.add(tuple(sorted((wires[a],wires[b]))))
 assert len(q)==products(h)
 P=projection(h)
 assert all(len(v)==P[m] for m,v in proj.items())
 C=cells(h)
 for i,d in cols.items():
  hist=Counter(map(len,d.values()))
  assert dict(hist)=={s:n for (p,s),(n,j) in C.items() if i==p}
 return len(q),len(masks)
def pipeline_test(h=12):
 # Every target, every basis database, three query tapes. Group by the
 # exact surviving labels. This is a functional check, not the cost model.
 import random
 records=list(combinations(range(h),9))
 n=len(records)
 rng=random.Random(7635)
 width=3*n
 mask=(1<<width)-1
 ones=(1<<n)-1
 allbits=(1<<(n*width))-1
 repeat=allbits//ones
 images=[tuple(label(r)) for r in records]
 def at(v,m):
  return tuple(sorted(v[i] for i in range(9) if m>>i&1))
 def project(v,m):
  return tuple(-1 if m>>j&1 else v[j] for j in range(9))
 flags={}
 for length in (1,2):
  for e in combinations(range(h),length):
   z=sum(1<<i for i,r in enumerate(records) if set(e).issubset(r))
   flags[e]=(z|(z<<n)|(z<<(2*n)))
 query={e:(ones<<n)|(rng.getrandbits(n)<<(2*n)) for e in flags if len(e)==2}
 rows=schedule()
 cubic,late=routing()
 heads={(f,g) for f,g,l,t in rows}
 # One vector entry per basis record at each address and tape.
 tabs={}
 for p in (1,3,5,7):
  columns=defaultdict(list)
  for i,v in enumerate(images):
   columns[project(v,1<<p)].append((v[p],i))
  for fixed,entries in columns.items():
   names,indices=zip(*sorted(entries))
   table=[0]
   for j in indices:table.extend([a^(1<<j) for a in table])
   tabs[p,fixed]=names,table
 assert sum(len(t)-1-len(w) for w,t in tabs.values())==layout(cells(h),10**14)[3]
 def spread(x):
  y=0
  while x:
   a=x&-x;x-=a;y|=ones<<((a.bit_length()-1)*n)
  return y
 def run(q):
  wide={e:spread(z) for e,z in q.items()}
  first=defaultdict(int);second=defaultdict(int)
  for f in {f for f,g in heads}:
   p=next(i for i in (1,3,5,7) if f>>i&1)
   partner=(f^(1<<p)).bit_length()-1
   for (j,v),(names,table) in tabs.items():
    if j!=p:continue
    keys=[q[tuple(sorted((x,v[partner])))] for x in names]
    word=0
    for i in range(width):
     index=sum(((z>>i)&1)<<k for k,z in enumerate(keys))
     word|=table[index]<<(n*i)
    first[f,project(v,f)]^=word
  for f,g in heads:
   for (j,v),word in first.items():
    if j==f:
     second[f,g,project(v,g)]^=word&wide[at(v,g)]
  ans=defaultdict(int);products_used={};exc=set()
  terminals=defaultdict(list)
  for (f,g,l,t),dests in rows.items():
   terminals[f,g].append((l,t,dests))
  for (f,g,v),word in second.items():
   for l,t,dests in terminals[f,g]:
    if frozenset((l,t)) in late:
     a,b=sorted((at(v,l),at(v,t)))
     if (a,b) not in products_used:products_used[a,b]=wide[a]&wide[b]
     z=word&products_used[a,b]
    else:
     x=next(i for i in (l,t) if cubic.get(frozenset((f,g,i)))==(f,g,i))
     exc.add((f,g,x))
     z=(word&wide[at(v,x)])&wide[at(v,t if x==l else l)]
    for dst in dests:ans[at(v,dst)]^=z
  assert exc==set(cubic.values()) and len(products_used)==products(h)
  assert set(ans)==set(flags)
  return ans
 a=run(query);b=run({e:z^flags[e] for e,z in query.items()})
 decoded=0
 for e in flags:decoded^=(a[e]^b[e])&spread(flags[e])
 assert decoded==sum(1<<(n*i+i%n) for i in range(width))
 return dict(h=h,targets=n,basis_databases=n,tapes=3,cases=n*width,exceptional_rows=25)

def small_case_test():
 return dict(passed=True,pipeline=pipeline_test(),coefficients=algebra(),projection=tiny(12),decoder=route_check(18,9,True))
def native_points():
 h=H;Q=comb(h,2);n=comb(h,9)
 assert n>=10**K
 S,R,U,GP=layout(cells(h),10**(K+3))
 L,D=route_check(h)
 GQ=L+2*Q
 srv=dict(S=S,R=R,B=R,U=U,GP=GP,GA=U+stages(h)+products(h),Cq=Q,Ca=Q+h)
 return [dict(params=dict(h=h,k=K,routing=L,reused=D),n0=n,servers=[srv,dict(srv)],GQ=GQ,GR=3*(Q+h)-1,kc='perfect',kp='perfect')]
def nominations():return []
def details(k):
 x=native_points()[0];s=x['servers'][0]
 side=[str(s[t]) for t in 'S R B U GA GP Cq Ca'.split()]
 r=dict(S=s['S'],P=s['S']+s['GP'],W=B*s['R']+s['GA'],C=s['Cq']+s['Ca'],L=x['GQ']+x['GR'])
 p=dict(id='pascal9-'+str(k),n0=str(x['n0']),s1=side,s2=side,gq=str(x['GQ']),gr=str(x['GR']),kc='p',kp='p')
 return p,{k:str(v) for k,v in r.items()}
if __name__=='__main__':
 arg=json.load(sys.stdin)
 assert arg['k']==K
 if arg['mode']=='small_case_test':print(json.dumps(small_case_test()))
 else:
  assert arg['mode']=='size'
  print(json.dumps([dict(point=native_points()[0],scores=details(K)[1])]))
