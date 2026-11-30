import Paper7.NormalBarrierQuotientMatrixApply

/-! Back substitution for the recorded binary pivots produces a genuine
preimage for every quotient address, including the empty matrix. -/
noncomputable section
namespace Paper7.NormalBarrier.QuotientRecovery.Triangular
open QuadraticVerifier BinaryBasis RankReduction.Tape

def adjust (a : Item k) (b : Bool) (x : X k) := if bit (form a.2 x)=b then x else x+unit a.1
def result_ (s : List (Item k×Bool)) := s.foldr (fun p x=>adjust p.1 p.2 x) 0
def tags (as : List (Item k)) (y : X as.length) := as.zip (ShiftVector.bytes y)
def inverse (as : List (Item k)) (y : X as.length) := result_ (tags as y)

theorem records (as : List (Item k)) (y : X as.length) : (tags as y).map Prod.fst=as :=
  List.map_fst_zip (ShiftVector.size y).ge
theorem targets (as : List (Item k)) (y : X as.length) : (tags as y).map Prod.snd=ShiftVector.bytes y :=
  List.map_snd_zip (ShiftVector.size y).le

theorem bit_inj : Function.Injective bit := by
  intro a b h;rcases field_zero_or_one a with rfl|rfl <;> rcases field_zero_or_one b with rfl|rfl <;>simp_all [bit]
theorem fixed_ (a : Item k) (b : Bool) (x : X k) (on : entry a.2 a.1=1) :
    bit (form a.2 (adjust a b x))=b := by
  unfold adjust;split
  · assumption
  · rw [map_add,unit_eq,unit_value,on,bit_add];cases eq_:bit (form a.2 x) <;>cases b <;>simp_all [bit]
theorem kept (a : Item k) (b : Bool) (v : X k) (s : Row k) (zero : entry s a.1=0) :
    form s (adjust a b v)=form s v := by
  unfold adjust;split
  · rfl
  · rw [map_add,unit_eq,unit_value,zero,add_zero]

theorem valid (s : List (Item k×Bool)) (ordered : Ordered (s.map Prod.fst)) :
    ∀ b∈s,bit (form b.1.2 (result_ s))=b.2 := by
  induction s with
  | nil=>simp
  | cons a s ih=>
    cases ordered with
    | cons _ on off tail=>
      intro v hv
      change bit (form v.1.2 (adjust a.1 a.2 (result_ s)))=_
      rcases List.mem_cons.mp hv with rfl|mem
      · exact fixed_ _ _ _ on
      · rw [kept _ _ _ _ (off v.1 (List.mem_map.mpr ⟨v,mem,rfl⟩))];exact ih tail v mem

theorem right (as : List (Item k)) (order : Ordered as) (y : X as.length) : matrix as (inverse as y)=y := by
  have checks := valid (tags as y) (by rw [records];exact order)
  funext i;apply bit_inj
  have into : i.val<(tags as y).length := by simp [tags,ShiftVector.size]
  let pair := (tags as y)[i.val]
  have eq_:=checks pair (List.getElem_mem into)
  have l : pair.1=as.get i := by simp [pair,tags,List.get_eq_getElem]
  have r : pair.2=bit (y i) := by simp [pair,tags,ShiftVector.bytes]
  change bit (form (as.get i).2 (result_ (tags as y)))=bit (y i)
  rwa [l,r] at eq_

end Paper7.NormalBarrier.QuotientRecovery.Triangular
#print axioms Paper7.NormalBarrier.QuotientRecovery.Triangular.right

