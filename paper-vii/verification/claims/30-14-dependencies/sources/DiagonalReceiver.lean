import Paper7.AlgebraPermissionLucasPort
import Paper7.NativeDfsFileCallback

noncomputable section
namespace Paper7.DiagonalCompose
open CircuitLanguages Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter
open NativeDfsControl NativeDfsControl.Files

structure Header where
  p : ℕ
  d : ℕ
  k : ℕ
  b3 : ℕ
  b5 : ℕ
  b19 : ℕ
  h : ℕ
  n : ℕ

def Header.dimensions (a : Header) : Fin 8 → ℕ :=
  PermissionLucasFile.dimensions (a.p-1) a.d a.k a.b3 a.b5 a.b19 a.h a.n
def Header.bytes (a : Header) : List Bool :=
  (RawFamily.header a.dimensions 8 le_rfl).flatMap (NativeGraphFrame.bytes (by decide : 8 ≤ 252))
def payloadByte (b : Bool) : List Bool :=
  NativeGraphFrame.bytes (by decide : 8 ≤ 252) (.payload b)
def terminator : List Bool :=
  NativeGraphFrame.bytes (by decide : 8 ≤ 252) .end_
def Header.arg (a : Header) (x : FinitePrecision.Word a.p) : Input :=
  PermissionLucasPort.input a.p a.d a.k a.b3 a.b5 a.b19 a.h a.n x

theorem exact_frame (a : Header) (x : FinitePrecision.Word a.p) :
    Fields.bits (a.arg x) =
      a.bytes ++ (NativeBinary.encode a.p x).flatMap payloadByte ++ terminator := by
  unfold Header.arg PermissionLucasPort.input
  rw [RawFamily.binarySource, NativeGraphFrame.exact_bytes]
  simp only [RawFamily.file, List.flatMap_append, List.flatMap_map, List.flatMap_singleton,
    Header.bytes, Header.dimensions, terminator, List.append_assoc]
  rfl

theorem assemble_pair {α : Type u} (a : α → Header) (x : (i : α) → FinitePrecision.Word (a i).p) :
    Prints (fun i => pair (NativeBinary.encode (a i).p (x i)) (a i).bytes)
      (fun i => Fields.bits ((a i).arg (x i))) := by
  let r := fun i => NativeBinary.encode (a i).p (x i)
  let h := fun i => (a i).bytes
  let src := fun i => pair (r i) (h i)
  have remap := (fst_ r h).then_ (substitute r payloadByte)
  have head := snd_ r h
  have end_ := constant src terminator
  apply (head.append (remap.append end_)).congr
  intro i
  simpa only [r, h, List.append_assoc] using (exact_frame (a i) (x i)).symm

theorem additive
    (D E : Decider) (o : Fin D.k) (s : Fin E.k) (raw arg out : Input)
    (t u P Q : ℕ) (front : FileCall.Returns D o raw arg t P)
    (back : FileCall.Returns E s arg out u Q) :
    ∃v ≤ t+1+u, FileCall.Returns (call D o E) (Preparation.slot o s) raw out v (max P Q) :=
  FileCall.executed D o E s raw arg out t u P Q front back

theorem from_source {α : Type v}
    (raw query out : α → List Bool) (a : α → Header)
    (x : (i : α) → FinitePrecision.Word (a i).p)
    (front : Prints raw query) (header : Prints raw (fun i => (a i).bytes))
    (D : Decider) (o : Fin D.k) :
    ∃Z : Decider, ∃z : Fin Z.k, ∃C e : ℕ, ∀i t W,
    FileCall.Returns D o (Fields.word (query i))
      (Fields.word (NativeBinary.encode (a i).p (x i))) t W →
    (∀f, PermissionLucasPort.Reads f → Fields.bits (f ((a i).arg (x i)))=out i) →
    let P := C*((raw i).length+(NativeBinary.encode (a i).p (x i)).length+1)^e
    ∃u ≤ P+t, FileCall.Returns Z z (Fields.word (raw i)) (Fields.word (out i)) u (P+W) := by
  classical
  obtain ⟨R,r,f,B,b,run_,reads⟩ := PermissionLucasPort.ordinary
  let ans := fun i => NativeBinary.encode (a i).p (x i)
  let input := fun i => pair (ans i) (raw i)
  have save : Prints input (fun i => pair (ans i) (a i).bytes) :=
    (fst_ ans raw).both ((snd_ ans raw).then_ header)
  let result := fun i => Fields.bits (f ((a i).arg (x i)))
  have post : Prints input result :=
    Prints.raw (save.then_ (assemble_pair a x)) run_ (fun _ => rfl)
  obtain ⟨Z,z,C,e,joined⟩ := callback front post D o
  refine ⟨Z,z,C,e,?_⟩
  intro i t W cb good
  simpa only [result, good f reads] using joined i t W cb

theorem from_joint_frontend {α : Type v}
    (raw query out : α → List Bool) (a : α → Header)
    (x : (i : α) → FinitePrecision.Word (a i).p)
    (front : Prints raw (fun i => pair (query i) (a i).bytes))
    (D : Decider) (o : Fin D.k) :
    ∃Z : Decider, ∃z : Fin Z.k, ∃A b C e : ℕ, ∀i t W,
    FileCall.Returns D o (Fields.word (query i))
      (Fields.word (NativeBinary.encode (a i).p (x i))) t W →
    (∀f, PermissionLucasPort.Reads f → Fields.bits (f ((a i).arg (x i)))=out i) →
    let P := A*((raw i).length+1)^b
    let Q := C*((pair (query i) (a i).bytes).length+(NativeBinary.encode (a i).p (x i)).length+1)^e
    ∃u ≤ P+1+Q+t, FileCall.Returns Z z (Fields.word (raw i)) (Fields.word (out i)) u (max P (Q+W)) := by
  let hdr := fun i => (a i).bytes
  let mid := fun i => pair (query i) (hdr i)
  obtain ⟨F,f,A,b,first_⟩ := front.returns
  obtain ⟨G,g,C,e,back_⟩ := from_source mid query out a x (fst_ query hdr) (snd_ query hdr) D o
  refine ⟨call F f G,Preparation.slot f g,A,b,C,e,?_⟩
  intro i t W evaluated correct
  obtain ⟨k,hk,start_⟩ := first_ i
  obtain ⟨j,hj,finish_⟩ := back_ i t W evaluated correct
  obtain ⟨u,hu,whole_⟩ := additive F G f g _ _ _ k j k _ start_ finish_
  refine ⟨u,?_,space_mono whole_ (Nat.max_le.mpr ⟨hk.trans (Nat.le_max_left ..), Nat.le_max_right ..⟩)⟩
  dsimp [mid,hdr] at hj ⊢
  omega

#print axioms exact_frame
#print axioms assemble_pair
#print axioms additive
#print axioms from_source
#print axioms from_joint_frontend
end Paper7.DiagonalCompose
