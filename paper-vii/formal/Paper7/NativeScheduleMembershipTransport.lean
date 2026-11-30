import Paper7.NativeScheduleMembershipUpper

/-! Pull back the actual two-assignment verifier along a polynomial file
printer. The source may carry its declared widths and phase budgets in
another format. Resizing the real witness costs a prefix split and padding. -/
noncomputable section
namespace Paper7.NativeScheduleMembership.Physical
open NativeRecognition NativeDfsControl NativeDfsControl.Files
attribute [local irreducible] Prints
variable {α : Type} (raw : α→Files.Word) (Q : α→Question)
def rawCap (a : α) := 2*((raw a).length+1)^1
abbrev RawWitness := Witness raw 2 1

def mapped (v : RawWitness raw) : Candidate :=
  ⟨Q v.1,NativeBoolean.BinaryCode.padded (rawCap raw v.1) (cap (Q v.1)) v.2⟩

theorem resize_bits {from_ to_ : ℕ} (x : Fin from_→Bool) :
    List.ofFn (NativeBoolean.BinaryCode.padded from_ to_ x)=
      (List.ofFn x++List.replicate to_ false).take to_ := by
  apply List.ext_getElem
  · simp
  · intro i h h'
    rw [List.getElem_ofFn,List.getElem_take]
    by_cases a : i<from_
    · rw [List.getElem_append_left (by simpa only [List.length_ofFn] using a),List.getElem_ofFn]
      simp [NativeBoolean.BinaryCode.padded,a]
    · rw [List.getElem_append_right (by simpa only [List.length_ofFn] using Nat.le_of_not_gt a)]
      simp [NativeBoolean.BinaryCode.padded,a]

theorem mapped_file (make : Prints raw (Question.file ∘ Q)) :
    Prints (witnessFile (c:=2) (d:=1) raw) (querySource ∘ mapped raw Q) := by
  let s := @witnessFile α raw 2 1
  let R := fun u : RawWitness raw=>raw u.1
  let line_ := fun u : RawWitness raw=>List.ofFn u.2
  have file : Prints s (fun u=>(Q u.1).file) := (fst_ R line_).then_ (make.reindex Sigma.fst)
  have budget : Prints s (fun u=>tally (cap (Q u.1))) :=
    (file.length_.successor.tallyTimes 2).congr (fun _=>by simp [cap])
  have fill : Prints s (fun u=>List.replicate (cap (Q u.1)) false) :=
    (budget.then_ (substitute _ (fun _=>[false]))).congr (fun a=>by rw [zero_sub];simp [tally])
  have ext_ := (snd_ R line_).append fill
  have prefix_ := (measured_prefix budget ext_ (fun _=>by simp [tally])).1
  apply file.both (prefix_.congr ?_)
  intro u
  change _=List.ofFn (NativeBoolean.BinaryCode.padded (rawCap raw u.1) (cap (Q u.1)) u.2)
  rw [resize_bits];simp [tally,line_]

theorem raw_upper (make : Prints raw (Question.file ∘ Q))
    (bound : ∀a,(Q a).n+(Q a).n≤rawCap raw a) :
    Upper raw (Question.depends ∘ Q) := by
  apply certificates 2 1 (bad ∘ mapped raw Q) ((mapped_file raw Q make).then_ (checked_witness.reindex (mapped raw Q)))
  intro a
  change ¬(Q a).depends ↔ _
  rw [pair_witness]
  constructor
  · rintro ⟨y,hy⟩
    let x := NativeBoolean.BinaryCode.padded (cap (Q a)) (rawCap raw a) y
    let u : Candidate := mapped raw Q ⟨a,x⟩
    have eq (side : Bool) : probe u side=probe ⟨Q a,y⟩ side := by
      funext i
      have n := bound a
      have m := enough (Q a)
      have l : i.val<(Q a).n := i.isLt
      have c : start (Q a).n side+i.val<cap (Q a) := by cases side <;>simp [start] <;>omega
      have r : start (Q a).n side+i.val<rawCap raw a := by cases side <;>simp [start] <;>omega
      change NativeBoolean.BinaryCode.padded _ _ x ⟨start (Q a).n side+i.val,c⟩=_
      simp only [NativeBoolean.BinaryCode.padded,r,dif_pos,x,c]
      rfl
    refine ⟨x,?_⟩
    change bad u=true
    simp only [bad,given,BoolJob.result]
    rw [eq false,eq true]
    exact hy
  · rintro ⟨x,h⟩
    exact ⟨(mapped raw Q ⟨a,x⟩).2,h⟩

end Paper7.NativeScheduleMembership.Physical
