import Paper7.MainUniformCorrectionWords

/-! Bijection between binary ranks below the exact correction count
and the original increasing-position touched/deleted masks. Both
directions refer to the variables in the original declared order. -/
noncomputable section
namespace Paper7.MainUniform.Corrections
open scoped BigOperators

theorem counts (xs:List Symbol):occupied xs=(xs.map (fun a=>if a.isSome then 1 else 0)).sum:=by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>simp only [occupied,List.countP_cons,List.map_cons,List.sum_cons] at ih ⊢
                  rw [ih,Nat.add_comm]
def fromSets {n:ℕ} (E D:Finset (Fin n)):List Symbol:=List.ofFn (fun v=>if v∈E then some (decide (v∈D)) else none)
theorem size_sets {n:ℕ} (E D:Finset (Fin n)):(fromSets E D).length=n:=List.length_ofFn
theorem charged {n:ℕ} (E D:Finset (Fin n)):occupied (fromSets E D)=E.card:=by
  rw [counts,fromSets,List.map_ofFn,List.sum_ofFn]
  calc
    _ = ∑i:Fin n,if i∈E then 1 else 0:=by
      apply Finset.sum_congr rfl;intro i _
      by_cases h:i∈E <;>simp [h]
    _ = E.card:=by simp

def symbolAt {n:ℕ} (w:List Symbol) (i:Fin n):Symbol:=(w[i.val]?).getD none
def touched {n:ℕ} (w:List Symbol):Finset (Fin n):=Finset.univ.filter (fun i=>(symbolAt w i).isSome)
def deleted {n:ℕ} (w:List Symbol):Finset (Fin n):=Finset.univ.filter (fun i=>symbolAt w i=some true)
theorem cut {n:ℕ} (w:List Symbol):deleted (n:=n) w⊆touched w:=by
  intro i h;have eq_:(symbolAt w i)=some true:=by simpa [deleted] using h
  simp [touched,eq_]
theorem reconstruct {n:ℕ} (w:List Symbol) (len:w.length=n):fromSets (touched (n:=n) w) (deleted w)=w:=by
  apply List.ext_getElem
  · exact (size_sets ..).trans len.symm
  · intro i il ir
    let v:Fin n:=⟨i,by omega⟩
    have vl:symbolAt w v=w[i]:=by simp [symbolAt,v,List.getElem?_eq_getElem ir]
    simp only [fromSets,List.getElem_ofFn]
    change (if v∈touched w then some (decide (v∈deleted w)) else none)=_
    simp only [touched,deleted,Finset.mem_filter,Finset.mem_univ,true_and,vl]
    cases w[i] with
    | none=>rfl
    | some b=>cases b <;>rfl

theorem recover {n:ℕ} (E D:Finset (Fin n)) (sub:D⊆E):
    touched (fromSets E D)=E ∧ deleted (fromSets E D)=D:=by
  have at_ (i:Fin n):symbolAt (fromSets E D) i=(if i∈E then some (decide (i∈D)) else none):=by
    have len:i.val<(fromSets E D).length:=by rw [size_sets];exact i.isLt
    rw [symbolAt,List.getElem?_eq_getElem len];simp [fromSets]
  constructor <;>ext i
  · simp only [touched,Finset.mem_filter,Finset.mem_univ,true_and,at_]
    by_cases h:i∈E <;>simp [h]
  · simp only [deleted,Finset.mem_filter,Finset.mem_univ,true_and,at_]
    by_cases h:i∈D
    · simp [h,sub h]
    · by_cases e:i∈E <;>simp [h,e]

theorem whole (n q:ℕ) (E D:Finset (Fin n)) (budget:E.card≤q) (sub:D⊆E):
    ∃!r:Fin (MainVisits.corrections n q),touched (word n q r.val)=E ∧ deleted (word n q r.val)=D:=by
  let s:=fromSets E D
  obtain ⟨size,exact_⟩:=inverse s q (by simpa only [s,charged] using budget)
  rw [show s.length=n from size_sets ..] at size exact_
  let k:Fin (MainVisits.corrections n q):=⟨rank q s,by rw [original_count];exact size⟩
  refine ⟨k,?_,?_⟩
  · change touched (word n q (rank q s))=E ∧ deleted (word n q (rank q s))=D
    rw [exact_];exact recover E D sub
  · intro other h
    have eq_:word n q other.val=s:=by
      rw [←reconstruct (word n q other.val) (length_word ..),h.1,h.2]
    apply Fin.ext
    change other.val=rank q s
    rw [←eq_,rank_word n q _ (other.isLt.trans_eq (original_count ..))]

end Paper7.MainUniform.Corrections
#print axioms Paper7.MainUniform.Corrections.reconstruct
#print axioms Paper7.MainUniform.Corrections.whole
