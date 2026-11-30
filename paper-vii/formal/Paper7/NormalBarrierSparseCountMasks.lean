import Paper7.NormalBarrierSparseLearnTerms
import Paper7.WordSimulationPrimitives
import Paper7.NormalBarrierCounting

noncomputable section
namespace Paper7.NormalBarrier.SparseCount
open SparseRecognition (Support)
open LowWeight LowWeight.Physical
open scoped BigOperators
def chosen (s j:ℕ):Finset (Fin s):=Finset.univ.filter (fun i=>j.testBit i.val=true)
def maskEquiv (s:ℕ):Fin (2^s)≃Finset (Fin s) where
  toFun j:=chosen s j.val
  invFun J:=(WordSimulation.bitWord (indicator J)).toFin
  left_inv j:=by
    have h:indicator (chosen s j.val)=WordSimulation.bits (BitVec.ofFin j):=by
      funext i;simp only [indicator,chosen,Finset.mem_filter,Finset.mem_univ,true_and]
      change decide (j.val.testBit i.val=true)=j.val.testBit i.val
      cases j.val.testBit i.val <;>rfl
    change (WordSimulation.bitWord (indicator (chosen s j.val))).toFin=j;rw [h,WordSimulation.bitWord_bits,BitVec.toFin_ofFin]
  right_inv J:=by
    ext i
    simp only [chosen,Finset.mem_filter,Finset.mem_univ,true_and]
    change (WordSimulation.bitWord (indicator J)).getLsbD i.val=true ↔ i∈J
    rw [WordSimulation.bitWord_digit];exact decide_eq_true_iff

def group (ts:List (Support w)) (J:Finset (Fin ts.length)):=J.biUnion ts.get
def weight (w s h:ℕ):ℤ:=if s=0 then 0 else (-2:ℤ)^(s-1)*2^(w-h)
def term (ts:List (Support w)) (J:Finset (Fin ts.length)):=weight w J.card (group ts J).card
def integer (ts:List (Support w)) (j:ℕ):=term ts (chosen ts.length j)
def running (ts:List (Support w)) (a:ℕ):ℤ:=∑j∈Finset.range a,integer ts j
theorem next (ts:List (Support w)) (a:ℕ):running ts (a+1)=running ts a+integer ts a:=Finset.sum_range_succ _ _

theorem complete (ts:List (Support w)) (h:ts.Nodup):running ts (2^ts.length)=(trueCount ts.toFinset:ℤ):=by
  classical
  let T:=ts.toFinset;let e:Fin ts.length↪Support w:=⟨ts.get,List.nodup_iff_injective_get.mp h⟩
  let f:=fun J:Finset (Support w)=>weight w J.card (unionOf J).card
  have grouped (J:Finset (Fin ts.length)):unionOf (J.map e)=group ts J:=by ext i;simp [unionOf,group,e]
  have total:(∑J:Finset (Fin ts.length),term ts J)=∑H∈T.powerset,f H:=by
    apply Finset.sum_bij (fun J _=>J.map e)
    · intro J _;apply Finset.mem_powerset.mpr;intro A ha;obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp ha
      exact List.mem_toFinset.mpr (List.get_mem ..)
    · intro _ _ _ _ eq;exact Finset.map_injective e eq
    · intro H hh;let J:=Finset.univ.filter (fun i:Fin ts.length=>ts.get i∈H)
      refine ⟨J,Finset.mem_univ _,?_⟩;ext A;constructor
      · intro ha;obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp ha;exact (Finset.mem_filter.mp hi).2
      · intro ha;have m:A∈ts:=List.mem_toFinset.mp ((Finset.mem_powerset.mp hh) ha)
        obtain ⟨i,ie⟩:=List.mem_iff_get.mp m;exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ie ▸ ha⟩,ie⟩
    · intro J _;simp only [term,f,Finset.card_map,grouped]
  calc
    running ts (2^ts.length)=∑j:Fin (2^ts.length),integer ts j.val:=(Fin.sum_univ_eq_sum_range _ _).symm
    _=∑J:Finset (Fin ts.length),term ts J:=(maskEquiv ts.length).sum_comp (term ts)
    _=∑H∈T.powerset,f H:=total
    _=sumCount ts.toFinset:=by
      rw [←Finset.sum_erase_add _ _ (Finset.empty_mem_powerset T)]
      have empty:f ∅=0:=rfl
      rw [empty,add_zero,sumCount,Fintype.card_fin]
      apply Finset.sum_congr rfl;intro H hH
      have pos:=Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hH))
      simp only [f,weight,if_neg pos]
    _=(trueCount ts.toFinset:ℤ):=(count_expansion _).symm

end Paper7.NormalBarrier.SparseCount
#print axioms Paper7.NormalBarrier.SparseCount.maskEquiv
#print axioms Paper7.NormalBarrier.SparseCount.complete
