import Formalization.Poly3.AreaBounce

open Narayana

namespace NC3

/-- The `area` and `bounce` statistics on `NC3` form a Narayana pair. -/
theorem area_bounce_pair (n : ℕ) : pair 3 n (area (n := n + 2)) (bounce (n := n + 2)) :=
  pair_of_equiv Poly3.area Poly3.bounce _ _ Poly3.equivNC3 Poly3.toNC3_area Poly3.toNC3_bounce
    (Poly3.area_bounce_pair n)

end NC3
