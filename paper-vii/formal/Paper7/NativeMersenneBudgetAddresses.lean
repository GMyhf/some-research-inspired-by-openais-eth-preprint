import Paper7.NativeMersenneCEOriginalTable

/-! Independent positive-degree histograms give actual finite addresses of
the root budget on any padded sheet, including those with empty positions.
Degree and weight are bounded before any tensor coefficients are inspected. -/
noncomputable section
namespace Paper7.NativeMersenne.Budget
open ModeLabels SelectedRows SelectedPacket SelectedRecurrence NativePacketSum NativeModeCount
open scoped BigOperators

theorem histogram_fee {I Z:Type} [Fintype I] [Fintype Z] [DecidableEq Z] (f:I→Z) (w:Z→ℕ):
    ModeChoices.weight w (histogram f)=∑i,w (f i):=by
  classical
  unfold ModeChoices.weight histogram
  simp only [Finsupp.finset_sum_apply,Finset.sum_mul];rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _
  simp only [Finsupp.single_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]

theorem local_caps (S:Symbols B G) (room:2*k≤n)
    (β:Picked S→AddressOf (Fin (2*k)) k) (p:Fin B) (g:Fin G):
    (chosenAddress S room β p g).degree≤(if g=S p true then k else 0) ∧
    localWeight S (chosenAddress S room β) p g≤(if g=S p true then k*(2*k) else 0):=by
  by_cases h:g=S p true
  · subst g;rw [if_pos rfl,if_pos rfl]
    by_cases cross:S p false≠S p true
    · rw [localWeight,chosen_at S room β p cross,histogram_degree,Fintype.card_fin,histogram_fee]
      refine ⟨le_rfl,?_⟩
      calc _≤∑_i:Fin k,2*k:=Finset.sum_le_sum (fun i _=>(labelFor (β ⟨p,cross⟩) i).isLt)
           _=k*(2*k):=by simp
    · rw [localWeight,fixed_zero S room β p (not_ne_iff.mp cross)];simp [ModeChoices.weight]
  · rw [if_neg h,if_neg h,localWeight,other_at S room β p g h];simp [ModeChoices.weight]

def originalPick (S:Symbols B G) (room:2*k≤n) (fits:k≤M)
    (β:Picked S→AddressOf (Fin (2*k)) k):Pick (Modes S 0 n) M:=fun b=>
  ⟨chosenAddress S room β b.1 b.2,((local_caps S room β b.1 b.2).1).trans (by split <;>omega)⟩

theorem degree (S:Symbols B G) (room:2*k≤n) (fits:k≤M) (β:Picked S→AddressOf (Fin (2*k)) k):
    totalDegreeOf (originalPick S room fits β)≤B*k:=by
  unfold totalDegreeOf;rw [Fintype.sum_prod_type]
  calc _≤∑p:Fin B,∑g:Fin G,if g=S p true then k else 0:=
         Finset.sum_le_sum (fun p _=>Finset.sum_le_sum (fun g _=>(local_caps S room β p g).1))
       _=_:=by simp

theorem weight (S:Symbols B G) (room:2*k≤n) (β:Picked S→AddressOf (Fin (2*k)) k):
    SelectedRecurrence.weight S (chosenAddress S room β)≤B*(k*(2*k)):=by
  unfold SelectedRecurrence.weight;rw [Finset.sum_comm]
  calc _≤∑p:Fin B,∑g:Fin G,if g=S p true then k*(2*k) else 0:=
         Finset.sum_le_sum (fun p _=>Finset.sum_le_sum (fun g _=>(local_caps S room β p g).2))
       _=_:=by simp

def listing (S:Symbols B G) (room:2*k≤n) (fits:k≤M) (rows:B*k≤M) (precision:B*(k*(2*k))≤n)
    (β:Picked S→AddressOf (Fin (2*k)) k):PrintedMenu S 0 n M:=
  ⟨originalPick S room fits β,(degree S room fits β).trans rows,Nat.lt_succ_of_le ((weight S room β).trans precision)⟩

theorem menu (S:Symbols B G) (pos:0<k) (room:2*k≤n) (fits:k≤M) (rows:B*k≤M) (precision:B*(k*(2*k))≤n):
    2^(Fintype.card (Picked S)*k)≤Fintype.card (PrintedMenu S 0 n M):=by
  have inj:Function.Injective (listing S room fits rows precision):=by
    intro x y eq_;apply is_injective S room
    exact congrArg (fromPick S) (congrArg Subtype.val eq_)
  have card:=Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fun] at card
  exact (show 2^(Fintype.card (Picked S)*k)≤(Fintype.card (AddressOf (Fin (2*k)) k))^(Fintype.card (Picked S)) by
    rw [Nat.mul_comm,pow_mul];exact Nat.pow_le_pow_left (count_bounds k pos).1 _).trans card

end Paper7.NativeMersenne.Budget
#print axioms Paper7.NativeMersenne.Budget.menu
