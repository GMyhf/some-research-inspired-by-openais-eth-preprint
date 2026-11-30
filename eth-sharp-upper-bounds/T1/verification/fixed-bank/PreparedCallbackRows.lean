import SharpFixedNativeCallbackBank
import NativeProducerAssembly
import PhysicalWordEquality
import ConcreteWireCodec

namespace SharpETH.Fixed.PreparedBank
noncomputable section
open Paper7.NativeDfsControl.Files
open SharpETH.Fixed.NativeTable
open SharpETH.Fixed.Incidence
open SharpETH.Fixed.Producer

structure Signature where
  degree : Nat
  tag : Fin 4
  signs : List Bool
  deriving DecidableEq

/-- All parts are supplied row metadata, not a truth table.
Tag 0 = signed, 1 = equality, 2 = fixed zero, 3 = free. -/
def Signature.code (q : Signature) : Word :=
  pair (tally q.degree) (pair (tally q.tag.val) q.signs)

def Signature.eval (q : Signature) (b : Word) : Bool :=
  if q.tag=0 then
    (List.range q.degree).any (fun j =>
      match b[j]? with
      | none => false
      | some z => q.signs[2*j+z.toNat]?.getD false)
  else if q.tag=1 then equalRow b
  else if q.tag=2 then fixedZero b
  else true

def shapes (B : Nat) : List Signature :=
  (List.range (B+1)).flatMap (fun d =>
    (List.finRange 4).flatMap (fun t =>
      (masks (2*B)).map (fun w=>⟨d,t,w⟩)))

theorem shape_mem (B : Nat) (q : Signature) (hd : q.degree ≤ B)
    (hw : q.signs.length=2*B) :
    q ∈ shapes B := by
  obtain ⟨d,t,w⟩ := q
  change d≤B at hd
  exact List.mem_flatMap.mpr ⟨d,List.mem_range.mpr (by omega),
    List.mem_flatMap.mpr ⟨t,List.mem_finRange t,
      List.mem_map.mpr ⟨w,(mem_masks _ _).mpr hw,rfl⟩⟩⟩

theorem code_injective : Function.Injective Signature.code := by
  intro a b eq
  obtain ⟨ad,atg,aw⟩ := a
  obtain ⟨bd,bt,bw⟩ := b
  obtain ⟨h,k⟩ := pair_tensor_injective _ _ _ _ eq
  obtain ⟨t,s⟩ := pair_tensor_injective _ _ _ _ k
  have dd := congrArg List.length h
  have tt := congrArg List.length t
  simp [tally] at dd tt
  change aw=bw at s
  subst bd bw
  rw [show atg=bt from Fin.ext tt]

/-- Exact tail of one mask row; the vertex id will be read and printed
separately from the actual source file for every mask. -/
def tailWord (B : Nat) (q : Signature) (b : Word) : Word :=
  b ++ List.replicate (B-b.length) false ++ [q.eval b]

def taggedRows (B : Nat) (id : Word) (q : Signature) : Word :=
  (masks q.degree).flatMap (fun b => id ++ tailWord B q b)

theorem append_constants {I : Type} {src id : I → Word} (pid : Prints src id) (ws : List Word) :
    Prints src (fun i=>(ws.flatMap fun w=>id i++w)) := by
  induction ws with
  | nil => exact constant src []
  | cons a rest ih => exact (pid.append (constant src a)).append ih

theorem literal_branch (B : Nat) (q : Signature) :
    Prints (fun x : Word × Word => pair x.1 x.2)
      (fun x=>taggedRows B x.1 q) := by
  apply (append_constants (fst_ Prod.fst Prod.snd) ((masks q.degree).map (tailWord B q))).congr
  intro i
  simp only [List.flatMap_map,taggedRows]

theorem finite_dispatch (B : Nat) (l : List Signature) :
    Prints (fun x : Word × Signature => pair x.1 x.2.code)
      (fun x => if x.2 ∈ l then taggedRows B x.1 x.2 else []) := by
  let src : Word × Signature → Word := fun x => pair x.1 x.2.code
  induction l with
  | nil => simpa using constant src []
  | cons q qs ih =>
    let pass := fun x : Word × Signature => if x.2.code = q.code then [true] else []
    have t : Prints src pass :=
      ((snd_ Prod.fst (fun x : Word × Signature=>x.2.code)).both
        (constant src q.code)).then_ (physical_word_equality (fun x : Word × Signature=>x.2.code) (fun _=>q.code))
    have yes : Prints src (fun x=>taggedRows B x.1 q) :=
      (literal_branch B q).reindex (fun x : Word × Signature=>(x.1,x.2.code))
    apply (Prints.ifEmpty t ih yes).congr
    intro x
    by_cases e : x.2=q
    · simp [e,pass]
    · have ec : x.2.code ≠ q.code := fun h=>e (code_injective h)
      simp [List.mem_cons,e,ec,pass]

theorem actual_row (B : Nat) {I : Type} (id : I → Word) (q : I → Signature)
    (hd : ∀ i,(q i).degree≤B) (hw : ∀ i,(q i).signs.length=2*B) :
    Prints (fun i=>pair (id i) (q i).code) (fun i=>taggedRows B (id i) (q i)) := by
  apply ((finite_dispatch B (shapes B)).reindex (fun i=>(id i,q i))).congr
  intro i
  simp [shape_mem _ _ (hd i) (hw i)]

#print axioms shape_mem
#print axioms code_injective
#print axioms actual_row
open Paper7.NativeDfsControl

def allRows {N : Nat} (s : CallbackShape N) (q : Fin N → Signature) (j : Nat) : Word :=
  if h : j<N then taggedRows s.bound (s.id ⟨j,h⟩) (q ⟨j,h⟩) else []

theorem collected_eq_rowsBits {N : Nat} (s : CallbackShape N) (q : Fin N → Signature)
    (hd : ∀ i,(q i).degree=s.degree i) (correct : ∀ i b,b.length=s.degree i →
      (q i).eval b=s.eval i b) :
    Paper7.NativeDfsBatch.collected (allRows s q) N = NativeCallbackBank.rowsBits s := by
  unfold Paper7.NativeDfsBatch.collected NativeCallbackBank.rowsBits callbackRows
  rw [← List.map_coe_finRange N,List.flatMap_map,List.flatMap_assoc]
  apply List.flatMap_congr
  intro i _
  unfold allRows
  rw [dif_pos i.isLt]
  unfold taggedRows
  rw [hd i,List.flatMap_map]
  apply List.flatMap_congr
  intro b hb
  have bb := (mem_masks _ _).mp hb
  rw [tailWord,correct i b bb]
  simp only [bankKey,List.append_assoc]

/-- Fixed B is a compilation parameter, not an input exponent. Runtime
and tape costs are polynomial in the actual measured context for that B.
The caller supplies a native indexed metadata printer, not row/value data. -/
theorem actual_descriptor {I : Type} (B : Nat) (src : I → Word) (n nv : I → Nat)
    (s : ∀ i, CallbackShape (nv i)) (q : ∀ i, Fin (nv i) → Signature)
    (sb : ∀ i,(s i).bound=B) (pos : ∀ i,0<nv i)
    (hw : ∀ i j, (q i j).signs.length=2*B)
    (hd : ∀ i j,(q i j).degree=(s i).degree j)
    (correct : ∀ i j b,b.length=(s i).degree j → (q i j).eval b=(s i).eval j b)
    (vertexCount : Computes src (fun i=>tally (nv i)))
    (wordWidth : Computes src (fun i=>tally (n i)))
    (prepared : Computes (fun z : Σ i : I, Fin (nv i)=>pair (src z.1) (tally z.2.val))
      (fun z=>pair ((s z.1).id z.2) (q z.1 z.2).code)) :
    Computes src (fun i=>NativeCallbackBank.descriptor (s i) (n i)) := by
  let J := Σ i : I, Fin (nv i)
  have one (z : J) : (q z.1 z.2).degree≤B := by
    rw [hd z.1 z.2,←sb z.1]
    exact (s z.1).small z.2
  have row : Computes (fun z : J=>pair (src z.1) (tally z.2.val))
      (fun z=>allRows (s z.1) (q z.1) z.2.val) := by
    apply (prepared.then_ (actual_row B (fun z : J=>(s z.1).id z.2)
       (fun z=>q z.1 z.2) one (fun z=>hw z.1 z.2)).computes).congr
    intro z
    unfold allRows
    rw [dif_pos z.2.isLt,sb z.1]
  have rows := collect_rows src nv (fun i=>allRows (s i) (q i)) pos row
  have bank := ((copy src).computes.both vertexCount).then_ rows
  apply (wordWidth.both bank).congr
  intro i
  rw [collected_eq_rowsBits (s i) (q i) (hd i) (correct i)]
  rfl

#print axioms collected_eq_rowsBits
#print axioms actual_descriptor

end
end SharpETH.Fixed.PreparedBank


