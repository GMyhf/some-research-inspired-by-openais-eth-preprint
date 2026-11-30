import Paper7.RegionHierarchyDemand
import Paper7.WordMultiTapeComposition

namespace Paper7.RegionHierarchy
open WordSimulation.MultiTape

def Inside (N:ℕ) (m:Config q k B):Prop:=∀i,-(N:ℤ)≤m.head i ∧ m.head i≤(N:ℤ)

theorem Inside.enlarge {x:Config q k B} {N N':ℕ} (s:Inside N x) (le:N≤N'):Inside N' x:=by
  intro i;have hs:=s i;have h:(N:ℤ)≤(N':ℤ):=by exact_mod_cast le
  exact ⟨(neg_le_neg h).trans hs.1,hs.2.trans h⟩

structure Slice (M:Machine q k B) (bound:ℕ) (x y:Config q k B) (t:ℕ):Prop where
  final_:run M x t=y
  all_:∀i≤t,Inside bound (run M x i)

theorem Slice.zero {M:Machine q k B} {N:ℕ} {x:Config q k B} (ok:Inside N x):Slice M N x x 0:=
  ⟨rfl,fun i h=>by
    have eq:i=0:=by omega
    subst i;exact ok⟩

theorem Slice.weaken {M:Machine q k B} {N N' t:ℕ} {x y:Config q k B} (s:Slice M N x y t) (le:N≤N'):Slice M N' x y t:=
  ⟨s.final_,fun i hi=>(s.all_ i hi).enlarge le⟩

theorem Slice.last {M:Machine q k B} {N t:ℕ} {x y:Config q k B} (s:Slice M N x y t):Inside N y:=s.final_ ▸ s.all_ t (le_refl _)

theorem Slice.before {M:Machine q k B} {N t:ℕ} {x y z:Config q k B} (ok:Inside N x) (one:step M x=y) (s:Slice M N y z t):Slice M N x z (t+1):=by
  refine ⟨by rw [ReductionCalls.run_front,one,s.final_],?_⟩
  intro i hi;cases i with
  | zero=>exact ok
  | succ j=>rw [ReductionCalls.run_front,one];exact s.all_ j (by omega)

theorem Slice.then_ {M:Machine q k B} {N t u:ℕ} {x y z:Config q k B} (a:Slice M N x y t) (b:Slice M N y z u):Slice M N x z (t+u):=by
  refine ⟨by rw [Sequential.run_add,a.final_,b.final_],?_⟩
  intro i hi
  by_cases front:i≤t
  · exact a.all_ i front
  · have gap:i=t+(i-t):=by omega
    rw [gap,Sequential.run_add,a.final_];exact b.all_ (i-t) (by omega)

end Paper7.RegionHierarchy
#print axioms Paper7.RegionHierarchy.Slice.then_

