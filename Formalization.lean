/- Polyominoes -/
import Formalization.Poly.basic
import Formalization.Poly.utils
import Formalization.Poly.AreaBounce
import Formalization.Poly.toNC
import Formalization.Poly.toNC_Area

/- Noncrossing partitions -/
import Formalization.Noncrossing.basic
import Formalization.Noncrossing.Stats
import Formalization.Noncrossing.MaximaPacketsMinimumGaps
import Formalization.Noncrossing.AreaSkip_distrib
import Formalization.Noncrossing.SkipMingarc

/- NC3 (k = 3 noncrossing partitions) -/
import Formalization.NC3.basic
import Formalization.NC3.toNC
import Formalization.NC3.toNC_stats
import Formalization.NC3.AreaBounce
import Formalization.NC3.AreaBounceFlip
import Formalization.NC3.AreaLeap
import Formalization.NC3.AreaMag
import Formalization.NC3.AreaSkew
import Formalization.NC3.SkipLeap
import Formalization.NC3.SkipMag
import Formalization.NC3.SkipSkew
import Formalization.NC3.SkipSkewFlip

/- Poly3 (three-column polyomino model) -/
import Formalization.Poly3.basic
import Formalization.Poly3.toNC3
import Formalization.Poly3.toPoly
import Formalization.Poly3.toPoly_AreaBounce
import Formalization.Poly3.AreaBounce

/- q,t-polynomial framework and Narayana polynomials -/
import Formalization.qt.Polynomial
import Formalization.qt.Narayana
import Formalization.qt.NarayanaPositive
import Formalization.qt.Symmetric

/-!
# q,t-Learning project – reader-facing index

This file is a reader-facing index of the project.  It intentionally imports a
curated set of files and highlights representative declarations rather than
serving as a lint target for every auxiliary development file.
-/


-- ══════════════════════════════════════════════════════════════════════════
--  §1  Polyominoes
-- ══════════════════════════════════════════════════════════════════════════

/-! ### Polyomino paths and polyominoes with area/bounce statistics -/

#check PolyominoPath
#check Polyomino
#check Polyomino.area
#check Polyomino.bounce

/-! ### (area, bounce) pairing for polyominoes -/

#check Polyomino.area_bounce_pair

/-! ### Bijection between polyominoes and noncrossing partitions -/

#check Phi
#check Psi
#check Poly_NC_equiv

/-! ### Area translation between Poly and NC -/

#check Polyomino.Phi_area
#check NC.Psi_area


-- ══════════════════════════════════════════════════════════════════════════
--  §2  Noncrossing partitions
-- ══════════════════════════════════════════════════════════════════════════

/-! ### Core definition -/

#check NC

/-! ### Statistics on general noncrossing partitions -/

#check NC.skip
#check NC.area
#check NC.mingarc

/-! ### A bijection from NC to NC -/

#check NC.maximaPacketsMinimumGapsEquiv

/-! ### Area and skip are equidistributed -/

#check NC.areaSkip_skip_eq_area_forwardMap
#check NC.EquallyDistributed_area_skip

/-! ### (skip, mingarc) pairing -/

#check NC.skip_mingarc_pair


-- ══════════════════════════════════════════════════════════════════════════
--  §3  NC3 (k = 3 noncrossing partitions)
-- ══════════════════════════════════════════════════════════════════════════

/-! ### Core definition and statistics -/

#check NC3
#check NC3.skip
#check NC3.mag
#check NC3.leap
#check NC3.skew
#check NC3.area
#check NC3.bounce
#check NC3.bounceFlip
#check NC3.skewFlip

/-! ### Bijection between NC (k = 3) and the NC3 model -/

#check NC3.toNC
#check NC.toNC3
#check NC.equivNC3

/-! ### Stat compatibility across the NC ↔ NC3 bijection -/

#check NC.toNC3_skip
#check NC3.toNC_skip
#check NC3.toNC_area
#check NC.toNC3_area
#check NC3.toNC_mingarc
#check NC.toNC3_skewFlip

/-! ### NC3 Narayana-pair results -/

#check NC3.area_bounce_pair
#check NC3.area_bounceFlip_pair
#check NC3.bounce_bounceFlip_equiv
#check NC3.area_leap_pair
#check NC3.area_skew_pair
#check NC3.skip_leap_equiv
#check NC3.skip_leap_pair
#check NC3.skip_skew_equiv
#check NC3.skip_skew_pair
#check NC3.skip_skewFlip_pair
#check NC3.area_mag_pair
#check NC3.skip_mag_pair


-- ══════════════════════════════════════════════════════════════════════════
--  §4  Poly3 (three-column polyomino model)
-- ══════════════════════════════════════════════════════════════════════════

/-! ### Core definition and statistics -/

#check Poly3
#check Poly3.area
#check Poly3.bounce

/-! ### Bijection between Poly3 and NC3, and stat compatibility -/

#check NC3.toPoly3
#check Poly3.toNC3
#check Poly3.equivNC3
#check Poly3.toNC3_area
#check NC3.toPoly3_area
#check Poly3.toNC3_bounce
#check NC3.toPoly3_bounce

/-! ### Bijection between Poly3 and Polyomino (m = 3) -/

#check Poly3.toPolyomino
#check Polyomino.toPoly3
#check Poly3.equivPolyomino

/-! ### Stat compatibility -/

#check Poly3.toPolyomino_area
#check Poly3.toPolyomino_bounce

/-! ### (area, bounce) pairing -/

#check Poly3.area_bounce_pair


-- ══════════════════════════════════════════════════════════════════════════
--  §5  q,t-polynomial framework
-- ══════════════════════════════════════════════════════════════════════════

/-! ### Abstract q,t-polynomials and equidistribution -/

#check qtPoly
#check EquallyDistributed₂
#check equallyDistributed₂_iff_qtPoly_eq

/-! ### Narayana pair definition and q,t-Narayana polynomial -/

#check Narayana.pair
#check Narayana.qtPoly

/-! ### Coefficientwise positivity of incremental Narayana polynomials -/

#check Narayana.narayanaCoeff
#check Narayana.incrementalNarayanaPositive

/-! ### Symmetry of the q,t-Narayana polynomial for m = 3 -/

#check Narayana.qtPoly_3_symm
