import HighBranchRequest
import Mathlib.Data.Finset.Sort

namespace SharpETH.HighLaunch
open scoped BigOperators
open SharpETH.Compact
set_option autoImplicit false
set_option warningAsError true

def boolSet {V : Type} [Fintype V] [DecidableEq V] (b : V → Bool) : Finset V :=
  Finset.univ.filter (fun x => b x)

def boolSetEquiv (V : Type) [Fintype V] [DecidableEq V] : (V → Bool) ≃ Finset V where
  toFun := boolSet
  invFun s x := decide (x∈s)
  left_inv b := by funext x; cases h : b x <;> simp [boolSet,h]
  right_inv s := by ext x; simp [boolSet]

theorem high_eq (q : Query) (h : q.H → Bool) : q.high h = q.H :=
  branch_high_eq q h

def complementarySet (q : Query) (g : {v : Fin q.n // v∉q.H} → Bool) : Finset (Fin q.n) :=
  (boolSet g).map ⟨Subtype.val, Subtype.val_injective⟩

theorem complementaryDisjoint (q : Query) (g : {v : Fin q.n // v∉q.H} → Bool) :
    Disjoint (complementarySet q g) q.H := by
  apply Finset.disjoint_left.mpr
  intro v hv bad
  obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp hv
  exact w.property bad

theorem complementaryMem (q : Query) (g : {v : Fin q.n // v∉q.H} → Bool)
    (v : {i : Fin q.n // i ∉ q.H}) :
    v.val ∈ complementarySet q g ↔ g v = true := by
  unfold complementarySet
  constructor
  · intro hv
    obtain ⟨w,hw,eq⟩ := Finset.mem_map.mp hv
    change w.val=v.val at eq
    have same : w=v := Subtype.ext eq
    subst w
    exact (Finset.mem_filter.mp hw).2
  · intro hv
    exact Finset.mem_map.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩,rfl⟩


def complementEquiv (q : Query) (h : q.H → Bool) :
    ({v : Fin q.n // v∉q.H} → Bool) ≃ {S : Finset (Fin q.n) // Disjoint S (q.high h)} where
  toFun g := ⟨complementarySet q g, by rw [high_eq q h]; exact complementaryDisjoint q g⟩
  invFun S i := decide (i.val∈S.val)
  left_inv g := by
    funext v
    change decide (v.val∈complementarySet q g)=g v
    cases hv:g v <;> simp [complementaryMem,hv]
  right_inv S := by
    apply Subtype.ext
    ext i
    constructor
    · intro hi
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hi
      exact of_decide_eq_true ((Finset.mem_filter.mp hv).2)
    · intro hi
      have free : i∉q.H := by
        rw [←high_eq q h]
        exact Finset.disjoint_left.mp S.property hi
      exact Finset.mem_map.mpr ⟨⟨i,free⟩,by simp [boolSet,hi],rfl⟩

theorem joined_bits (q : Query) (h : q.H → Bool) (g : {v : Fin q.n // v∉q.H} → Bool) :
    boolSet (joinBits q.H h g) = complementarySet q g ∪ q.T h := by
  ext i
  by_cases hi:i∈q.H
  · have no : i∉complementarySet q g := fun a => Finset.disjoint_left.mp (complementaryDisjoint q g) a hi
    simp [boolSet,joinBits,Query.T,hi,no]
  · have r := complementaryMem q g ⟨i,hi⟩
    simp [boolSet,joinBits,Query.T,hi,r]

theorem recombine (q : Query) : (∑ h : q.H → Bool, q.liveCount h) = q.sourceCount := by
  classical
  have outer : (∑ x : Fin q.n → Bool, sourceIndicator q (boolSet x)) = q.sourceCount :=
    Fintype.sum_equiv (boolSetEquiv (Fin q.n)) (fun x=>sourceIndicator q (boolSet x))
      (sourceIndicator q) (fun _=>rfl)
  rw [←outer,branch_count_total q.H]
  apply Finset.sum_congr rfl
  intro h _
  let e := (LiveDomain.assignments (q.high h)).trans (complementEquiv q h).symm
  apply Fintype.sum_equiv e
  intro a
  rw [live_indicator_eq,joined_bits]
  have he := congrArg Subtype.val ((complementEquiv q h).apply_symm_apply ((LiveDomain.assignments (q.high h)) a))
  change complementarySet q (e a) = a.map (LiveDomain.embed (q.high h)) at he
  rw [he]

/-- A fixed increasing order on the source variable indices. -/
def highOrder (q : Query) : Fin q.H.card ≃ q.H := (q.H.orderIsoOfFin rfl).toEquiv

def highWord (q : Query) (g : Fin q.H.card → Bool) : q.H → Bool :=
  fun i=>g ((highOrder q).symm i)

theorem ordinal_count (q : Query) :
    (∑ g : Fin q.H.card → Bool, q.liveCount (highWord q g)) = q.sourceCount := by
  rw [←recombine q]
  exact Fintype.sum_equiv (Equiv.arrowCongr (highOrder q) (Equiv.refl Bool))
    (fun g=>q.liveCount (highWord q g)) q.liveCount (fun _=>rfl)

/-- Runtime call results come from the per-branch callback. This is a bounded
accumulator specification and not yet a compiled FileCall controller. -/
def aggregate (q : Query) (run : (q.H → Bool) → ℕ) : BitVec (q.n+1) :=
  walk (q.n+1) q.H.card (fun w=>run (highWord q w)) 0

theorem aggregate_exact (q : Query) (run : (q.H → Bool) → ℕ)
    (good : ∀ h, run h = q.liveCount h) :
    (aggregate q run).toNat = q.sourceCount := by
  have h : (∑ g : Fin q.H.card → Bool, run (highWord q g))=q.sourceCount := by
    simp only [good]
    exact ordinal_count q
  unfold aggregate
  have admissible : (∑ g : Fin q.H.card → Bool, run (highWord q g))≤2^q.n := by
    rw [h]
    exact q.source_count_bound
  exact (start_exact _ _ _ admissible).trans h

#print axioms recombine
#print axioms ordinal_count
#print axioms aggregate_exact
end SharpETH.HighLaunch
