import GapMain
import MFin
import Read

/-! The four theorems of the paper and Lemma 5.1. The build prints the axioms they use. -/

#check @WholeV4.gap_estimate
#check @WholeV4.isolation
#check @WholeV4.beyond
#check @WholeV4.focal_criterion
#check @WholeV4.matched_ellipsoid
#check @OpenRange.focal_eq
#check @OpenRange.TT_explicit
#check @OpenRange.IsMatched.nonneg
#print axioms WholeV4.gap_estimate
#print axioms WholeV4.isolation
#print axioms WholeV4.beyond
#print axioms WholeV4.focal_criterion
#print axioms WholeV4.matched_ellipsoid
#print axioms OpenRange.focal_eq
#print axioms OpenRange.TT_explicit
#print axioms OpenRange.IsMatched.nonneg
