import PreparedCallbackRows

namespace SharpETH.Fixed.PreparedBank
open SharpETH.Fixed.Incidence
open SharpETH.Fixed.NativeTable

/-- Two independent sign-presence bits per physical local port. In
particular, a clause containing both signs on a port is not collapsed. -/
def requirements (B : Nat) (lits : List (Nat × Bool)) : List Bool :=
  List.ofFn (fun j : Fin (2*B) => decide ((j.val/2, decide (j.val%2=1)) ∈ lits))

theorem requirements_len (B : Nat) (lits : List (Nat × Bool)) :
    (requirements B lits).length = 2*B := by simp [requirements]

theorem requirements_bit (B : Nat) (lits : List (Nat × Bool)) (i : Nat) (b : Bool)
    (hi : i<B) :
    (requirements B lits)[2*i+b.toNat]?.getD false = decide ((i,b)∈lits) := by
  have h : 2*i+b.toNat < (requirements B lits).length := by
    rw [requirements_len]
    cases b <;> simp <;> omega
  rw [List.getElem?_eq_getElem h]
  simp only [Option.getD_some,requirements,List.getElem_ofFn]
  change decide (((2*i+b.toNat)/2, decide ((2*i+b.toNat)%2=1))∈lits) = _
  have di : (2*i+b.toNat)/2=i := by
    cases b
    · simp [Bool.toNat]
    · simp [Bool.toNat]; omega
  have bi : decide ((2*i+b.toNat)%2=1)=b := by
    cases b <;> simp [Bool.toNat]
  rw [di,bi]

def signed (B d : Nat) (lits : List (Nat × Bool)) : Signature :=
  ⟨d,0,requirements B lits⟩

def other (B d : Nat) (t : Fin 4) : Signature :=
  ⟨d,t,List.replicate (2*B) false⟩

theorem signed_eval (B d : Nat) (lits : List (Nat × Bool)) (w : List Bool)
    (hd : d≤B) (hl : w.length=d) :
    (signed B d lits).eval w = rowEval (.signed lits) w := by
  apply Bool.eq_iff_iff.mpr
  simp only [signed,Signature.eval, ↓reduceIte, List.any_eq_true, List.mem_range, signed_row_iff]
  constructor
  · rintro ⟨i,hi,h⟩
    cases e : w[i]? with
    | none => simp [e] at h
    | some z =>
      refine ⟨(i,z),?_,e⟩
      rw [e] at h
      change (requirements B lits)[2*i+z.toNat]?.getD false=true at h
      rw [requirements_bit B lits i z (by omega)] at h
      exact of_decide_eq_true h
  · rintro ⟨⟨i,z⟩,hi,e⟩
    obtain ⟨il,_⟩ := List.getElem?_eq_some_iff.mp e
    change i<w.length at il
    refine ⟨i,by omega,?_⟩
    rw [e]
    change (requirements B lits)[2*i+z.toNat]?.getD false=true
    rw [requirements_bit B lits i z (by omega)]
    exact decide_eq_true hi

theorem equal_eval (B d : Nat) (w : List Bool) :
    (other B d 1).eval w = rowEval .equal w := by rfl

theorem zero_eval (B d : Nat) (w : List Bool) :
    (other B d 2).eval w = fixedZero w := by rfl

theorem free_eval (B d : Nat) (w : List Bool) :
    (other B d 3).eval w = true := by rfl

#print axioms requirements_bit
#print axioms signed_eval

section Actual
open SharpETH.Fixed.NativeIncidence
open SharpETH.Fixed.NativeCallbackBank

variable {L R n : Nat}

/-- The signature order is literal left clauses, fixed neutral left vertices,
right equality vertices, and free neutral right vertices. -/
def degreePredicate (kind : Fin L → RowKind) (B : Nat) :
    Fin ((L+n)+(R+n)) → Nat → Signature :=
  Fin.addCases
    (Fin.addCases (fun i d => match kind i with
       | .signed lits => signed B d lits
       | .equal => other B d 1)
      (fun _ d => other B d 2))
    (Fin.addCases (fun _ d => other B d 1)
      (fun _ d => other B d 3))

theorem degreePredicate_degree (kind : Fin L → RowKind) (B d : Nat)
    (i : Fin ((L+n)+(R+n))) :
    (degreePredicate (R:=R) (n:=n) kind B i d).degree=d := by
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · refine Fin.addCases (fun k=>?_) (fun k=>?_) j
    · simpa [degreePredicate] using (show (match kind k with
          | .signed lits => signed B d lits | .equal => other B d 1).degree=d from by
          cases kind k <;> rfl)
    · simp [degreePredicate,other]
  · refine Fin.addCases (fun k=>?_) (fun k=>?_) j
    · simp [degreePredicate,other]
    · simp [degreePredicate,other]

theorem degreePredicate_width (kind : Fin L → RowKind) (B d : Nat)
    (i : Fin ((L+n)+(R+n))) :
    (degreePredicate (R:=R) (n:=n) kind B i d).signs.length=2*B := by
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · refine Fin.addCases (fun k=>?_) (fun k=>?_) j
    · simp [degreePredicate]
      cases kind k <;> simp [signed,other,requirements_len]
    · simp [degreePredicate,other]
  · refine Fin.addCases (fun k=>?_) (fun k=>?_) j
    · simp [degreePredicate,other]
    · simp [degreePredicate,other]

theorem degreePredicate_eval (kind : Fin L → RowKind) (B d : Nat)
    (i : Fin ((L+n)+(R+n))) (w : List Bool) (hd : d≤B) (h : w.length=d) :
    (degreePredicate (R:=R) (n:=n) kind B i d).eval w=localPred kind i w := by
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · refine Fin.addCases (fun k=>?_) (fun k=>?_) j
    · simp [degreePredicate,localPred]
      cases e : kind k with
      | signed l => exact signed_eval B d l w hd h
      | equal => exact equal_eval B d w
    · simp [degreePredicate,localPred,zero_eval]
  · refine Fin.addCases (fun k=>?_) (fun k=>?_) j
    · simp [degreePredicate,localPred,equal_eval]
    · simp [degreePredicate,localPred,free_eval]
#print axioms degreePredicate_eval
end Actual

end SharpETH.Fixed.PreparedBank



