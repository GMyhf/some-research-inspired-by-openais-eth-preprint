import Paper7.RegionTableRecord
import Mathlib.Algebra.BigOperators.Fin

namespace Paper7.RegionHierarchy.Tables
open ReductionCalls FiniteThreshold
open scoped BigOperators

def subtotal (f:Fin n→ℕ) (r:ℕ):ℕ:=∑i∈Finset.range r,if hi:i<n then f ⟨i,hi⟩ else 0

theorem subtotal_next (f:Fin n→ℕ) (r:ℕ) (hr:r<n):subtotal f (r+1)=subtotal f r+f ⟨r,hr⟩:=by
  simp only [subtotal,Finset.sum_range_succ,dif_pos hr]

theorem subtotal_full (f:Fin n→ℕ):subtotal f n=∑i:Fin n,f i:=by
  rw [subtotal,←Fin.sum_univ_eq_sum_range];simp

def stages {D:Diagram n} {a:Fin n→ℕ} (U:ℕ) (W:Fin n→ℕ) (P:Code D a S):ℕ→Bank
  | 0=>⟨fun _=>false,0⟩
  | r+1=>let m:=stages U W P r
         if h:r<n then region U W P ⟨r,h⟩ (fun _=>false) m else m

def Ready {D:Diagram n} {a:Fin n→ℕ} (U:ℕ) (P:Code D a S) (m:Memory) (r:ℕ):Prop:=
  ∀v:Fin n,v.val<r → ∀x,Slot U m v x (P.evaluate v x)

theorem staged {D:Diagram n} {a:Fin n→ℕ} (U:ℕ) (W:Fin n→ℕ) (P:Code D a S)
    (N:n≤U) (ws:∀u,W u≤U) (width:∀u y,(P.evaluate u y).length=W u)
    (work:Fin n→ℕ) (price_:∀v y,recordTime U W P v y≤work v) (r:ℕ) (rFit:r≤n):
    let m:=stages U W P r;Ready U P m.mem r ∧ m.elapsed≤subtotal (fun v=>2^a v*work v) r:=by
  induction r with
  | zero=>
    exact ⟨fun v lt=>by omega,by simp [stages,subtotal]⟩
  | succ r ih=>
    have h:r<n:=by omega
    let v:Fin n:=⟨r,h⟩;let m:=stages U W P r
    obtain ⟨early,clock⟩:=ih (by omega)
    have init:Filled U P m.mem v (number (fun _:Fin (a v)=>false)):=by
      refine ⟨early,?_⟩;rw [empty_index];intro y lt;omega
    obtain ⟨filled,time_⟩:=region_result U W P v (fun _=>false) m N ws width (work v) (price_ v) init
    simp only [empty_index,Nat.sub_zero] at time_
    rw [stages,dif_pos h]
    refine ⟨?_,?_⟩
    · intro u lt y
      by_cases before:u.val<r
      · exact filled.earlier u before y
      · have eq:u=v:=Fin.ext (by change u.val=r;omega);subst u
        exact filled.current y (number_lt y)
    · rw [subtotal_next _ _ h];exact time_.trans (Nat.add_le_add_right clock _)

theorem all_files {D:Diagram n} {a:Fin n→ℕ} (U:ℕ) (W:Fin n→ℕ) (P:Code D a S)
    (N:n≤U) (ws:∀u,W u≤U) (width:∀u y,(P.evaluate u y).length=W u)
    (work:Fin n→ℕ) (price_:∀v y,recordTime U W P v y≤work v):
    let m:=stages U W P n;(∀v x,(load U W m.mem v x).1=P.evaluate v x) ∧ m.elapsed≤∑v:Fin n,2^a v*work v:=by
  obtain ⟨ready,clock⟩:=staged U W P N ws width work price_ n (le_refl _)
  exact ⟨fun v x=>loaded U W _ v x _ (width v x) (ready v v.isLt x),clock.trans_eq (subtotal_full _)⟩

end Paper7.RegionHierarchy.Tables
#print axioms Paper7.RegionHierarchy.Tables.all_files

