import TinySubset
import TinySign
import SliceTerms

/-! The actual left and right callbacks for the direct local Möbius loop.
The left computes one measured tracked coefficient jet, and the right
computes the canonical ±1 scalar from that same ordered subset mask.
The monomial list is restricted to q already-selected incidence items,
and the prepared common tracked bank is a designated input, not advice
for the current mask. -/
noncomputable section
set_option maxHeartbeats 1250000
namespace SharpETH.Compact.TinyCallback
open Paper7 Polynomial
open scoped BigOperators Polynomial
open MainDifferences NativeDfsActive NativeDfsLeaf NativeDfsLeaf.OwnerFile NativeDfsControl NativeDfsControl.Files
open PermissionCoordinateInput CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

structure Job where
  q : ℕ
  p : ℕ
  d : ℕ
  Y : ℕ
  terms : List (Finset (Fin q))
  fits : terms.length ≤ Y

def Job.bank (a : Job) := (TrackedLocalCall.archive a.p a.d a.Y ⟨0,Nat.zero_lt_succ _⟩).bank
def Job.monos (a : Job) := (MonomialScan.query a.terms ∅).bank
def Job.descriptor (a : Job) :=
  pair (tally a.p) (pair (tally (a.d+1)) (pair a.monos (pair (tally (a.Y+1)) a.bank)))
def Job.tiny (a : Job) : TinySubset.Data := ⟨a.q,a.p,a.d+1,a.descriptor⟩

def support {q : ℕ} (bs : List Bool) : Finset (Fin q) :=
  Finset.univ.filter (fun i : Fin q => (bs[i.val]?).getD false)

theorem support_bits {q : ℕ} (σ : Fin q→Bool) :
    List.ofFn (fun i : Fin q => decide (i∈support (List.ofFn σ))) = List.ofFn σ := by
  congr 1
  funext i
  have h : i.val < (List.ofFn σ).length := by simpa only [List.length_ofFn] using i.isLt
  simp only [support,Finset.mem_filter,Finset.mem_univ,true_and,List.getElem?_eq_getElem h,
    List.getElem_ofFn,Option.getD_some]
  cases σ i <;> rfl

def Job.entry (a : Job) (bs : List Bool) : Jet a.p (a.d+1) :=
  trackJet a.p a.d (monomialCount a.terms (support bs) : ℤ)

structure Ref where
  a : Job
  σ : Fin a.q→Bool
  i : Fin (a.tiny.graph.V + a.tiny.graph.H)

def Ref.bits (x : Ref) := List.ofFn x.σ

def Ref.source (x : Ref) :=
  (x.a.tiny.job x.a.entry).ask x.i x.bits

def Ref.left (x : Ref) : TrackedLocalCall.Job :=
  ⟨x.a.q,x.a.terms,support x.bits,x.a.p,x.a.d,x.a.Y,x.a.fits⟩

def Ref.right (x : Ref) : TinySign.Data :=
  ⟨x.a.p,x.a.d+1,x.bits⟩

def Ref.answer (x : Ref) := words x.a.p (x.a.d+1)
  (finiteReads x.a.p (x.a.d+1) (x.a.tiny.factor x.a.entry x.i x.bits))

theorem left_source : Prints Ref.source (fun x => x.left.source) := by
  let raw := copy Ref.source
  let desc := raw.first
  let mask := raw.second.second
  let terms := desc.second.second.first
  let tail := desc.second.second.second
  apply ((mask.both terms).both tail).congr
  intro x
  change pair (pair (List.ofFn x.σ) x.a.monos)
      (pair (tally (x.a.Y+1)) x.a.bank) = x.left.source
  unfold TrackedLocalCall.Job.source TrackedLocalCall.Job.mono TrackedLocalCall.Job.bank
  unfold NativeDfsControl.Archive.Query.file
  have h : List.ofFn (MonomialScan.query x.left.terms x.left.support).key = List.ofFn x.σ :=
    support_bits x.σ
  have hbank : (MonomialScan.query x.left.terms x.left.support).bank = x.a.monos :=
    MonomialScan.bank_independent_support x.left.terms x.left.support ∅
  rw [h,hbank]
  rfl

theorem right_source : Prints Ref.source (fun x => x.right.source) := by
  let raw := copy Ref.source
  exact raw.first.first.both (raw.first.second.first.both raw.second.second)

private theorem digits_zero (w : ℕ) (j : Fin w) : FiniteThreshold.digits w 0 j = false := by
  induction w with
  | zero => exact j.elim0
  | succ w ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · change decide (2^w≤0) = false
      exact decide_eq_false (Nat.not_le_of_gt (Nat.two_pow_pos w))
    · change FiniteThreshold.digits w (0%(2^w)) i = false
      rw [Nat.zero_mod]
      exact ih i

private def mark (bs : List Bool) := bs.flatMap (fun b => if b then [true] else [])

theorem field_mark (B i : ℕ) (fit : i < 2^B) :
    (mark (CircuitEncoding.Code.field B i)).length=0 ↔ i=0 := by
  unfold mark
  rw [List.length_eq_zero_iff,List.flatMap_eq_nil_iff]
  constructor
  · intro h
    have eq : FiniteThreshold.digits B i = FiniteThreshold.digits B 0 := by
      funext j
      have mj : FiniteThreshold.digits B i j ∈ CircuitEncoding.Code.field B i :=
        List.mem_ofFn.mpr ⟨j,rfl⟩
      have hz := h _ mj
      rw [digits_zero B j]
      cases hb : FiniteThreshold.digits B i j
      · rfl
      · simp [hb] at hz
    have hn := congrArg FiniteThreshold.number eq
    rwa [FiniteThreshold.number_digits B i fit,FiniteThreshold.number_digits B 0 (Nat.two_pow_pos _)] at hn
  · rintro rfl _ hb
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb
    rw [digits_zero]
    rfl

def Ref.vertexWord (x : Ref) := CircuitEncoding.Code.field x.a.tiny.graph.width x.i.val

theorem marked : Prints Ref.source (fun x => mark x.vertexWord) :=
  (copy Ref.source).second.first.then_ (substitute Ref.vertexWord (fun b => if b then [true] else []))

theorem actual_callback : Prints Ref.source Ref.answer := by
  let l := left_source.then_ (TrackedLocalCall.literal_entries.reindex Ref.left)
  let r := right_source.then_ (TinySign.literal_sign.reindex Ref.right)
  apply (marked.ifEmpty l r).congr
  intro x
  have cap : x.i.val < 2^(x.a.tiny.graph.width) := by
    have pos : 1≤x.a.tiny.graph.width := Nat.succ_le_succ (Nat.zero_le _)
    have bound : 2 ≤ 2^(x.a.tiny.graph.width) := by simpa only [pow_one] using
      (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) pos)
    exact (show x.i.val<2 from x.i.isLt).trans_le bound
  simp only [Ref.vertexWord,field_mark _ _ cap]
  clear cap
  obtain ⟨a,σ,i⟩ := x
  change (if i.val=0 then
    (words a.p (a.d+1) (finiteReads a.p (a.d+1) (a.entry (List.ofFn σ))))
    else (⟨a.p,a.d+1,List.ofFn σ⟩ : TinySign.Data).out) = (⟨a,σ,i⟩ : Ref).answer
  have cut : i=(0:Fin 2) ∨ i=(1:Fin 2) := by
    have hc : i.val<2 := i.isLt
    by_cases z : i.val=0
    · exact Or.inl (Fin.ext z)
    · exact Or.inr (Fin.ext (by change i.val=1;omega))
  rcases cut with eq | eq
  · rw [eq,if_pos (show (0:Fin 2).val=0 from rfl)]
    unfold Ref.answer
    change _ = words a.p (a.d+1)
      (finiteReads a.p (a.d+1) (a.tiny.factor a.entry
        (Fin.castAdd a.tiny.graph.H a.tiny.zeroL) (List.ofFn σ)))
    rw [TinySubset.Data.factor,Fin.addCases_left]
  · rw [eq,if_neg (show (1:Fin 2).val≠0 by decide)]
    unfold Ref.answer
    change _ = words a.p (a.d+1)
      (finiteReads a.p (a.d+1) (a.tiny.factor a.entry
        (Fin.natAdd a.tiny.graph.V a.tiny.zeroR) (List.ofFn σ)))
    rw [TinySubset.Data.factor,Fin.addCases_right]
    rfl

theorem query_mask (a : Job) (σ : Fin a.q→Bool)
    (i : Fin (a.tiny.graph.V+a.tiny.graph.H)) :
    (Query.mk (a.tiny.job a.entry).geom σ i).ports = List.ofFn σ := by
  have h := combined_port (a.tiny.job a.entry).geom (fun _ bs => bs) σ i
  change rowEntry a.tiny.graph.x a.tiny.graph.y (fun _ bs => bs) (fun _ bs => bs) σ i = _ at h
  rw [←h]
  refine Fin.addCases (fun l=>?_) (fun r=>?_) i
  · have z : l = a.tiny.zeroL := @Subsingleton.elim (Fin 1) inferInstance _ _
    rw [z,rowEntry,Fin.addCases_left,left_ports,(TinySubset.end_word a.tiny σ).1]
  · have z : r = a.tiny.zeroR := @Subsingleton.elim (Fin 1) inferInstance _ _
    rw [z,rowEntry,Fin.addCases_right,right_ports,(TinySubset.end_word a.tiny σ).2]

def requestSize (a : Job) := 2*a.descriptor.length + 2*a.tiny.graph.width + a.q + 2

theorem ref_size (x : Ref) : x.source.length=requestSize x.a := by
  unfold Ref.source NativeDfsActive.Direct.Problem.ask requestSize
  rw [Product.pair_size,Product.pair_size,CircuitEncoding.Code.field_length,Ref.bits,List.length_ofFn]
  change 2*x.a.descriptor.length+(2*x.a.tiny.graph.width+x.a.q+1)+1 = _
  omega

theorem uniform_valid :
    ∃D : Decider, ∃d : Fin D.k, ∃C e : ℕ, ∀ a : Job,
      let P := C*(requestSize a+1)^e
      (a.tiny.job a.entry).valid D d P P := by
  obtain ⟨D,d,C,e,run⟩ := actual_callback.returns
  refine ⟨D,d,C,e,?_⟩
  intro a
  dsimp only
  intro σ i
  change ∃ t ≤ C*(requestSize a+1)^e, FileCall.Returns D d (Fields.word ((a.tiny.job a.entry).ask i
      (Query.mk (a.tiny.job a.entry).geom σ i).ports))
      (Fields.word (words a.p (a.d+1) ((a.tiny.job a.entry).entry i
        (Query.mk (a.tiny.job a.entry).geom σ i).ports))) t (C*(requestSize a+1)^e)
  rw [query_mask]
  let x : Ref := ⟨a,σ,i⟩
  obtain ⟨t,ht,c⟩ := run x
  rw [ref_size] at ht
  exact ⟨t,ht,space_mono c ht⟩

#print axioms support_bits
#print axioms left_source
#print axioms right_source
#print axioms field_mark
#print axioms marked
#print axioms actual_callback
#print axioms query_mask
#print axioms ref_size
#print axioms uniform_valid
def Job.word (a : Job) :=
  words a.p (a.d+1) (finiteReads a.p (a.d+1) (a.tiny.value a.entry))

/-- The bank-backed local subset loop has no remaining Valid hypothesis.
The ordinary direct run evaluates all masks and preserves the original
word precision. Setup is charged by the real graph printer included in
the very same file computation. -/
theorem executed :
    ∃Z : Decider, ∃o : Fin Z.k, ∃A a B b C c : ℕ, ∀ x : Job,
      let setup := C*(x.tiny.source.length+x.word.length+1)^c
      let root := B*(x.tiny.graph.source.length+1)^b
      let localCost := A*(requestSize x+1)^a
      ∃t ≤ setup+(2^x.q+1)*(root+784*3*localCost),
        FileCall.Returns Z o (Fields.word x.tiny.source) (Fields.word x.word)
          t (setup+root+256*localCost) := by
  obtain ⟨D,d,A,a,valid⟩ := uniform_valid
  obtain ⟨R,r,B,b,exec⟩ := TinySubset.ordinary_signed D d
  have before : Prints (fun x : Job => x.tiny.source) (fun x => x.tiny.graph.source) :=
    TinySubset.printed_graph.reindex Job.tiny
  have after_ : Prints (fun x : Job => pair x.word x.tiny.source) Job.word :=
    (copy (fun x : Job => pair x.word x.tiny.source)).first
  obtain ⟨Z,o,C,c,wrapped⟩ := callback before after_ R r
  refine ⟨Z,o,A,a,B,b,C,c,?_⟩
  intro x
  let localCost := A*(requestSize x+1)^a
  obtain ⟨t,ht,run⟩ := exec x.tiny x.entry localCost localCost (valid x)
  obtain ⟨u,hu,full⟩ := wrapped x t _ run
  refine ⟨u,?_ ,?_⟩
  · exact hu.trans (Nat.add_le_add_left ht _)
  · simpa only [Nat.add_assoc] using full

#print axioms executed

end SharpETH.Compact.TinyCallback