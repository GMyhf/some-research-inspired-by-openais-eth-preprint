import SharpFixedCallbackRows
import SharpFixedNativeLookup
import SharpFixedNativeIncidence
import Paper7.NativeBinaryMask

/- Source adapter to the CP74 physical archive bank, pending CP74 replay. -/
noncomputable section
namespace SharpETH.Fixed.NativeCallbackBank
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Incidence

def lookupLabel (s : CallbackShape N) (j : ℕ) (i : Fin (s.width+s.bound)) : Bool :=
  (((callbackRows s)[j]?.map Prod.fst).getD [])[i.val]?.getD false

def lookupValue (s : CallbackShape N) (j : ℕ) : Bool :=
  ((callbackRows s)[j]?.map Prod.snd).getD false

def nativeRequest (s : CallbackShape N) (p : ℕ) (i : Fin N) (bits : List Bool)
    (actual : bits.length=s.degree i) : NativeLookup.Request s.bound :=
  ⟨p,s.id i,bits,s.width+s.bound,(callbackRows s).length,lookupLabel s,lookupValue s,by
    have bound := s.small i
    simp only [NativeLookup.zeros,List.length_append,List.length_replicate,s.idWidth]
    omega⟩

def rowsBits (s : CallbackShape N) :
    List Bool := (callbackRows s).flatMap (fun pair=>pair.1++[pair.2])

theorem flat_word_length (s : CallbackShape N) :
    (rowsBits s).length = (callbackRows s).length*(s.width+s.bound+1) := by
  unfold rowsBits
  have H (rows : List (List Bool × Bool)) (ok : ∀ z ∈ rows, z ∈ callbackRows s) :
      (rows.flatMap (fun pair=>pair.1++[pair.2])).length=rows.length*(s.width+s.bound+1) := by
    induction rows with
    | nil => simp
    | cons a tl ih =>
      have width := row_key_length s a (ok a (List.mem_cons_self ..))
      simp only [List.flatMap_cons,List.length_append,List.length_nil,width,
        ih (fun p hp=>ok p (List.mem_cons_of_mem _ hp)),List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  exact H _ (fun _ h=>h)

theorem native_label_text (s : CallbackShape N) (j : Fin (callbackRows s).length) :
    List.ofFn (lookupLabel s j.val) = ((callbackRows s).get j).1 := by
  have hw := row_key_length s ((callbackRows s).get j) (List.get_mem ..)
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using hw.symm
  · intro i hi hj
    have hj' := j.isLt
    simp only [List.getElem_ofFn,lookupLabel,List.getElem?_eq_getElem hj',
      Option.map_some,Option.getD_some,List.get_eq_getElem]
    have hb : i < (callbackRows s)[j.val].1.length := hj
    rw [List.getElem?_eq_getElem hb]; rfl

theorem native_value_text (s : CallbackShape N) (j : Fin (callbackRows s).length) :
    lookupValue s j.val = ((callbackRows s).get j).2 := by
  simp [lookupValue]

theorem bank_agrees (s : CallbackShape N) (p : ℕ) (i : Fin N) (bits : List Bool)
    (degree : bits.length=s.degree i) :
    (NativeLookup.lookup (nativeRequest s p i bits degree)).bank=rowsBits s := by
  unfold Archive.Query.bank NativeMoment.blocks rowsBits
  rw [show (NativeLookup.lookup (nativeRequest s p i bits degree)).n =
    (callbackRows s).length from rfl]
  conv_lhs => rw [←List.map_coe_finRange (callbackRows s).length,List.flatMap_map]
  conv_rhs => rw [←List.finRange_map_get (callbackRows s),List.flatMap_map]
  apply List.flatMap_congr
  intro j _
  unfold Archive.Query.row
  rw [show (NativeLookup.lookup (nativeRequest s p i bits degree)).label j.val =
    lookupLabel s j.val from rfl, native_label_text,show
    (NativeLookup.lookup (nativeRequest s p i bits degree)).value j.val =
    lookupValue s j.val from rfl,native_value_text]

theorem native_answer_exact (s : CallbackShape N) (p : ℕ) (i : Fin N) (bits : List Bool)
    (degree : bits.length=s.degree i) :
    (NativeLookup.lookup (nativeRequest s p i bits degree)).answer=[s.eval i bits] := by
  have hit := callback_exact s i bits degree
  rw [←hit]
  unfold Archive.Query.answer NativeTable.scan
  rw [show (NativeLookup.lookup (nativeRequest s p i bits degree)).n =
    (callbackRows s).length from rfl]
  conv_lhs => rw [←List.map_coe_finRange (callbackRows s).length,List.flatMap_map]
  conv_rhs => rw [←List.finRange_map_get (callbackRows s),List.flatMap_map]
  apply List.flatMap_congr
  intro j _
  have eql :
      (NativeLookup.lookup (nativeRequest s p i bits degree)).key =
        (NativeLookup.lookup (nativeRequest s p i bits degree)).label j.val ↔
      NativeTable.bankKey s.bound (s.id i) bits = ((callbackRows s).get j).1 := by
    change (NativeLookup.lookup (nativeRequest s p i bits degree)).key = lookupLabel s j.val ↔ _
    rw [←show List.ofFn (NativeLookup.lookup (nativeRequest s p i bits degree)).key =
      NativeTable.bankKey s.bound (s.id i) bits from NativeLookup.key_text _,
      ←native_label_text s j]
    exact ⟨congrArg List.ofFn,fun he=>List.ofFn_injective he⟩
  unfold Archive.Query.hit
  have hv : (NativeLookup.lookup (nativeRequest s p i bits degree)).value j.val =
      ((callbackRows s).get j).2 := native_value_text s j
  by_cases he : NativeTable.bankKey s.bound (s.id i) bits = ((callbackRows s).get j).1
  · rw [if_pos (eql.mpr he),if_pos he,hv]
  · rw [if_neg (fun h=>he (eql.mp h)),if_neg he]
section Actual
open NativeIncidence
open NativeDfsActive NativeDfsActive.History NativeDfsNetwork.Directory NativeDfsNetwork.Directory.Creation
open CircuitEncoding.Code

variable {L R n : ℕ}
abbrev allVertices := (L+n)+(R+n)

def nativeShape (q : NativeIncidence.Input (L:=L) (R:=R) (n:=n))
    (kind : Fin L → RowKind) (B : ℕ)
    (bound : ∀ i : Fin (allVertices (L:=L) (R:=R) (n:=n)),
      arity (leftEnd q) (rightEnd q) i.val ≤ B) :
    CallbackShape (allVertices (L:=L) (R:=R) (n:=n)) where
  bound:=B
  width:=(graph q []).width
  id:=fun i=>field (graph q []).width i.val
  idWidth:=fun i=>field_length .. 
  idDistinct:=by
    intro i j h
    have valCap (k : Fin (allVertices (L:=L) (R:=R) (n:=n))) :
        k.val < 2^(graph q []).width := by
      apply (Nat.lt_two_pow_self (n:=(graph q []).width)).trans' 
      have kv := k.isLt
      change k.val < originWidth ((L+n)+(R+n)) (edges q)
      unfold originWidth charge
      dsimp [allVertices] at kv
      omega
    have left := read_field _ i.val (valCap i) []
    have right := read_field _ j.val (valCap j) []
    change field (graph q []).width i.val = field (graph q []).width j.val at h
    rw [List.append_nil,h] at left
    rw [List.append_nil] at right
    exact Fin.ext (congrArg Prod.fst (Option.some.inj (left.symm.trans right)))
  degree:=fun i=>arity (leftEnd q) (rightEnd q) i.val
  small:=bound
  eval:=localPred (n:=n) (R:=R) kind

def descriptor (s : CallbackShape N) (n : ℕ) : List Bool := Files.pair (tally n) (rowsBits s)

theorem request_of_actual (q : NativeIncidence.Input (L:=L) (R:=R) (n:=n))
    (kind : Fin L → RowKind) (B : ℕ)
    (bound : ∀ i : Fin (allVertices (L:=L) (R:=R) (n:=n)),
      arity (leftEnd q) (rightEnd q) i.val ≤ B)
    (a : Fin (edges q) → Bool) (i : Fin (allVertices (L:=L) (R:=R) (n:=n))) :
    let s:=nativeShape q kind B bound
    let h:=(countingJob q (descriptor s n) kind).job
    let bits:=NativeLookup.requestBits h a i
    let actual : bits.length=s.degree i := History.query_length _
    NativeLookup.source (nativeRequest s (n+1) i bits actual)=h.ask i bits := by
  intro s h bits actual
  unfold NativeLookup.source Direct.Problem.ask
  rw [bank_agrees]
  rfl

theorem constant_bits (n : ℕ) (b : Bool) :
    NativeBinary.encode (n+1) (if b=true then 1 else 0) =
      b :: NativeLookup.zeros n := by
  cases b
  · have h : (if false=true then 1 else 0 : FinitePrecision.Word (n+1)) =
      ((0 : ℕ) : FinitePrecision.Word (n+1)) := by simp
    rw [h,NativeBinary.encode_cast,NativeBinary.low_zero]
    rfl
  · have h : (if true=true then 1 else 0 : FinitePrecision.Word (n+1)) =
      ((1 : ℕ) : FinitePrecision.Word (n+1)) := by simp
    rw [h,NativeBinary.encode_cast]
    change true :: BitStream.low n 0 [] = _
    rw [NativeBinary.low_zero]
    rfl

theorem reply_of_actual (q : NativeIncidence.Input (L:=L) (R:=R) (n:=n))
    (kind : Fin L → RowKind) (B : ℕ)
    (bound : ∀ i : Fin (allVertices (L:=L) (R:=R) (n:=n)),
      arity (leftEnd q) (rightEnd q) i.val ≤ B)
    (a : Fin (edges q) → Bool) (i : Fin (allVertices (L:=L) (R:=R) (n:=n))) :
    let s:=nativeShape q kind B bound
    let h:=(countingJob q (descriptor s n) kind).job
    let bits:=NativeLookup.requestBits h a i
    let actual : bits.length=s.degree i := History.query_length _
    (NativeLookup.lookup (nativeRequest s (n+1) i bits actual)).answer ++
      NativeLookup.zeros ((nativeRequest s (n+1) i bits actual).p-1) =
        PermissionCoordinateInput.words h.g.p h.g.ell (h.entry i bits) := by
  intro s h bits actual
  rw [native_answer_exact]
  change (localPred (n:=n) (R:=R) kind i bits :: NativeLookup.zeros n) =
    PermissionCoordinateInput.words (n+1) 1 (localEntry kind i bits)
  rw [←constant_bits n (localPred (n:=n) (R:=R) kind i bits)]
  simp [PermissionCoordinateInput.words,localEntry]

/-- The generated callback tape, its physical input/output word, and the
machine uniform polynomial cap are bound on the same native job. The
remaining outer hypothesis is the incidence degree cap on the supplied
already ordered graph, not a premise that any callback computes correctly. -/
def boundTable (q : NativeIncidence.Input (L:=L) (R:=R) (n:=n))
    (kind : Fin L → RowKind) (B : ℕ)
    (bound : ∀ i : Fin (allVertices (L:=L) (R:=R) (n:=n)),
      arity (leftEnd q) (rightEnd q) i.val ≤ B) :
    let s:=nativeShape q kind B bound
    NativeLookup.BoundTable B (countingJob q (descriptor s n) kind).job := by
  let s:=nativeShape q kind B bound
  let h:=(countingJob q (descriptor s n) kind).job
  let req := fun a i=>nativeRequest s (n+1) i (NativeLookup.requestBits h a i)
    (History.query_length _)
  refine ⟨req,request_of_actual q kind B bound,reply_of_actual q kind B bound,
     2*(descriptor s n).length+2+(2*s.width+2+B),?_⟩
  intro a i
  rw [show NativeLookup.source (req a i)=h.ask i (NativeLookup.requestBits h a i)
    from request_of_actual q kind B bound a i]
  unfold Direct.Problem.ask
  rw [Paper7.NativeDfsLeaf.Product.pair_size,Paper7.NativeDfsLeaf.Product.pair_size,field_length]
  have portDegree := History.query_length (Paper7.NativeDfsLeaf.OwnerFile.Query.mk h.geom a i)
  have hB := bound i
  change (NativeLookup.requestBits h a i).length = arity (leftEnd q) (rightEnd q) i.val at portDegree
  change 2*(descriptor s n).length+
    (2*s.width+(NativeLookup.requestBits h a i).length+1)+1 ≤ _
  omega
theorem literal_validity (B : ℕ) :
    ∃ D : Decider, ∃ d : Fin D.k, ∃ A e : ℕ,
      ∀ {L R n : ℕ} (q : NativeIncidence.Input (L:=L) (R:=R) (n:=n))
        (kind : Fin L → RowKind)
        (bound : ∀ i : Fin (allVertices (L:=L) (R:=R) (n:=n)),
          arity (leftEnd q) (rightEnd q) i.val ≤ B),
        let s := nativeShape q kind B bound
        let h := (countingJob q (descriptor s n) kind).job
        let b := boundTable q kind B bound
        h.valid D d (A*(b.cap+1)^e) (A*(b.cap+1)^e) := by
  obtain ⟨D,d,A,e,go⟩ := NativeLookup.actual_callback B
  refine ⟨D,d,A,e,?_⟩
  intro L R n q kind bound
  exact go _ (boundTable q kind B bound)
#print axioms request_of_actual
#print axioms reply_of_actual
#print axioms native_answer_exact
#print axioms literal_validity
end Actual
end SharpETH.Fixed.NativeCallbackBank










