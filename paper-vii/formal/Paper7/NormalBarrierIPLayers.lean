import Paper7.NormalBarrierIPDiagonal
import Paper7.NormalBarrierEdgeCount

/-! Count the exact surviving diagonal slots by cardinality, and apply
the answer to the *canonical integer bit of the original graph* on
every induced-matching box, at every actual denominator shift. -/

noncomputable section
namespace Paper7.NormalBarrier.IPPrecision
open scoped BigOperators Matrix
open Filtered Crossing DNNF
variable {I:Type*} [Fintype I] [DecidableEq I]

def budget (k p:ℕ) := ∑j∈Finset.Icc 1 (min k p),k.choose j

theorem count_eq (I:Type*) [Fintype I] [DecidableEq I] (p:ℕ) : count I p=budget (Fintype.card I) p := by
  classical
  let A := (Finset.univ:Finset (Finset I)).filter (fun s => s.Nonempty ∧ s.card≤p)
  have nc : count I p=A.card := by
    let e : {s:Finset I // s.Nonempty ∧ s.card≤p}≃A := Equiv.subtypeEquivRight (fun s => by simp [A])
    rw [count,Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]
  let D := Finset.Icc 1 (min (Fintype.card I) p)
  have into : A.toSet.MapsTo Finset.card D := by
    intro s hs
    obtain ⟨ne,low⟩ := (Finset.mem_filter.mp hs).2
    exact Finset.mem_Icc.mpr ⟨ne.card_pos,le_min (Finset.card_le_univ _) low⟩
  rw [nc,Finset.card_eq_sum_card_fiberwise into]
  apply Finset.sum_congr rfl; intro j hj
  have limits := Finset.mem_Icc.mp hj
  have fiber : A.filter (fun s => s.card=j)=(Finset.univ:Finset I).powersetCard j := by
    ext s
    simp only [A,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_powersetCard,Finset.subset_univ]
    constructor
    · exact fun h => h.2
    · intro eq; exact ⟨⟨Finset.card_pos.mp (by omega),by rw [eq]; exact limits.2.trans (min_le_right ..)⟩,eq⟩
  rw [fiber,Finset.card_powersetCard,Finset.card_univ]

theorem least_binomial (p g:ℕ) (pos:0<p) : IsLeast {n | Factors (table (I := I) p g) n}
    (budget (Fintype.card I) p) := count_eq I p ▸ least_states p g pos

variable {V:Type} [LinearOrder V] [Fintype V] {G:Graph V} {S:Finset V}

def graphBit (G:Graph V) (u:V→Bool) : ℤ := if Even (hits G u) then 0 else 1

theorem matching_hits (M:Matching G S) (x y:Finset M.edges) :
    hits G (M.box (fun i => decide (i∈x)) (fun i => decide (i∈y)) false)=(x∩y).card := by
  rw [M.hits_box]
  have eq : Finset.univ.filter (fun i:M.edges => i∈x ∧ i∈y)=x∩y := by ext i; simp
  rw [←eq,Finset.card_filter]
  apply Finset.sum_congr rfl; intro i _
  by_cases hx:i∈x <;> by_cases hy:i∈y <;> simp [digit,hx,hy]

def graphTable (M:Matching G S) (p g:ℕ) : Matrix (Dim M.edges) (Dim M.edges) (ZMod (2^(p+g))) :=
  Matrix.of fun x y => (2:ZMod (2^(p+g)))^g*
    ((graphBit G (M.box (fun i => decide (i∈subset x)) (fun i => decide (i∈subset y)) false):ℤ):ZMod (2^(p+g)))

theorem graph_table (M:Matching G S) (p g:ℕ) : graphTable M p g=table (I := M.edges) p g := by
  ext a b; simp only [graphTable,Matrix.of_apply,table,scalar,graphBit,matching_hits,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]

theorem graph_least (M:Matching G S) (p g:ℕ) (positive:0<p) :
    IsLeast {n | Factors (graphTable M p g) n} (budget M.edges.card p) := by
  rw [graph_table]
  simpa using (least_binomial (I := M.edges) p g positive)

end Paper7.NormalBarrier.IPPrecision

#print axioms Paper7.NormalBarrier.IPPrecision.graph_least
