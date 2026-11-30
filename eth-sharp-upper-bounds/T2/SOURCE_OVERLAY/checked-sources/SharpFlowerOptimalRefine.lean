import SharpFlowerWinner
import SharpFlowerBitmapRoundtrip

noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7

namespace ScanInput
variable {k : ℕ}
def bad (x : ScanInput k) (c : ℕ) (H : Finset (Fin x.n)) : Prop :=
  H.Nonempty ∧ H.card<c ∧ x.M^(c-H.card)≤(x.rows.filter (fun C=>H⊆C ∧ C.card=c)).length

theorem bad_query (x : ScanInput k) (i : ℕ) :
    x.bad (x.query i).target (x.query i).H ↔
      (x.query i).H.Nonempty ∧ (x.query i).H.card<(x.query i).target ∧
      x.M^((x.query i).target-(x.query i).H.card)≤(x.query i).rows.countP (x.query i).ok := by
  simp only [bad,List.countP_eq_length_filter]
  rfl

theorem code_of_bad (x : ScanInput k) (w : ∀ C∈x.rows, (C : Finset (Fin x.n)).card≤k)
    (c : ℕ) (H : Finset (Fin x.n)) (h : x.bad c H) :
    ∃ i<x.limit, (x.query i).target=c ∧ (x.query i).H=H := by
  have pos : 0<(x.rows.filter (fun C=>H⊆C ∧ C.card=c)).length :=
    (Nat.pow_pos x.mp).trans_le h.2.2
  cases he : x.rows.filter (fun C=>H⊆C ∧ C.card=c) with
  | nil=>rw [he] at pos; simp at pos
  | cons C Cs=>
    have mem : C∈x.rows.filter (fun C=>H⊆C ∧ C.card=c) := by rw [he];simp
    have eq : C.card=c := (List.mem_filter.mp mem).2 |> of_decide_eq_true |> And.right
    have c_le : c≤k := eq ▸ w C (List.mem_filter.mp mem).1
    obtain ⟨r,hr,rr⟩ := rank_covers H (h.2.1.le.trans c_le)
    change r<x.cap at hr
    let i:=c*x.cap+r
    have le : i<x.limit := by
      have s : (c+1)*x.cap ≤ (k+1)*x.cap := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at s
      change c*x.cap+r<(k+1)*x.cap
      omega
    refine ⟨i,le,?_,?_⟩
    · change (c*x.cap+r)/x.cap=c
      rw [Nat.mul_comm c,Nat.mul_add_div x.cap_pos,Nat.div_eq_of_lt hr,Nat.add_zero]
    · change heart k ⟨(c*x.cap+r)%x.cap,x.n⟩=H
      rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hr,rr]

theorem value_lt (c s k : ℕ) (hk : c≤k) :
    c*(k+1)+(k-s)<(k+1)*(k+1) := by
  have h := Nat.mul_le_mul_right (k+1) hk
  rw [Nat.succ_mul k]
  omega

theorem cost_of_bad (x : ScanInput k) (i : ℕ)
    (h : x.bad (x.query i).target (x.query i).H) :
    x.cost i=(x.query i).target*(k+1)+(k-(x.query i).H.card) := by
  unfold cost
  exact if_pos ((x.bad_query i).mp h)

theorem optimal_numeric (x : ScanInput k) (wid : ∀ C∈x.rows, (C : Finset (Fin x.n)).card≤k)
    (less : (x.incumbent x.limit).2<(k+1)*(k+1)) :
    let i:=(x.incumbent x.limit).1
    let C:=x.query i
    x.bad C.target C.H ∧
    ∀ (c : ℕ) (H : Finset (Fin x.n)), x.bad c H →
      C.target<c ∨ (C.target=c ∧ H.card≤C.H.card) := by
  obtain ⟨fit,score,m⟩ := (actual_winner_semantics x).2 less
  let i := (x.incumbent x.limit).1
  let C := x.query i
  have cb : x.bad C.target C.H := by
    by_contra no
    have z : x.cost i=(k+1)*(k+1) := by
      unfold cost
      exact if_neg (fun yes=>no ((x.bad_query _).mpr yes))
    rw [z] at score
    exact (Nat.ne_of_lt less) score.symm
  refine ⟨cb,?_⟩
  intro c H hh
  obtain ⟨j,jj,wc,heart_⟩ := x.code_of_bad wid c H hh
  have qbad : x.bad (x.query j).target (x.query j).H := by simpa only [wc,heart_] using hh
  have le := (m j jj).1
  rw [←score,x.cost_of_bad i cb,x.cost_of_bad j qbad,wc,heart_] at le
  have extra : C.H.card≤k := cb.2.1.le.trans (Nat.le_of_not_gt (mt (x.width i).mp (Nat.not_le_of_lt fit)))
  have extra' : H.card≤k := hh.2.1.le.trans (wc ▸ Nat.le_of_not_gt (mt (x.width j).mp (Nat.not_le_of_lt jj)))
  change C.target*(k+1)+(k-C.H.card)≤c*(k+1)+(k-H.card) at le
  rcases Nat.lt_trichotomy C.target c with lt_|eq|gt
  · exact Or.inl lt_
  · exact Or.inr ⟨eq,by change H.card≤C.H.card; rw [eq] at le; omega⟩
  · have z := Nat.mul_le_mul_right (k+1) gt
    rw [Nat.succ_mul] at z
    omega

theorem sentinel_no_bad (x : ScanInput k) (wid : ∀ C∈x.rows, (C : Finset (Fin x.n)).card≤k) :
    (x.incumbent x.limit).2=(k+1)*(k+1) ↔
      ∀ (c : ℕ) (H : Finset (Fin x.n)), ¬x.bad c H := by
  constructor
  · intro stop c H yes
    have bound := (actual_winner_semantics x).1.mp stop
    obtain ⟨j,hj,jc,jH⟩ := x.code_of_bad wid c H yes
    have jb : x.bad (x.query j).target (x.query j).H := by simpa only [jc,jH] using yes
    have lt_ := bound j hj
    rw [x.cost_of_bad j jb] at lt_
    have w : (x.query j).target≤k :=
      Nat.le_of_not_gt (mt (x.width j).mp (Nat.not_le_of_lt hj))
    exact (Nat.not_lt_of_ge lt_) (value_lt _ _ _ w)
  · intro h
    apply (actual_winner_semantics x).1.mpr
    intro j hj
    unfold cost
    rw [if_neg (fun yes=>h _ _ ((x.bad_query j).mpr yes))]
end ScanInput

#print axioms ScanInput.optimal_numeric
#print axioms ScanInput.sentinel_no_bad
end ETHSharpOuter.SparseDfs.Flower


