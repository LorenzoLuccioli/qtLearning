import Formalization.Poly3.toNC3
import Formalization.Poly3.toPoly_AreaBounce
import Formalization.qt.Narayana

open Narayana

namespace Poly3

/-- The `area` and `bounce` statistics on `Poly3` form a Narayana pair. -/
theorem area_bounce_pair (n : ℕ) : pair 3 n (area (n := n)) bounce :=
  pair_of_equiv Polyomino.area Polyomino.bounce _ _ equivPolyomino Polyomino.toPoly3_area
    Polyomino.toPoly3_bounce (fun _ ↦ congrFun rfl)

end Poly3
