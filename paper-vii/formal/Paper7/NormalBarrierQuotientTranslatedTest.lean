import Paper7.NormalBarrierQuotientTranslatedPoint

/-! Compare two translated restrictions at all q points of a slice.
The real field counter starts at zero; its final carry terminates the
header-preserving controller. Each individual gate call has short input. -/
noncomputable section
namespace Paper7.NormalBarrier.QuotientRecovery.TranslatedTest
open QuadraticVerifier RankReduction.Physical.Walsh BinaryModulus.Physical.Voting
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.MaskFile
open WalshTape WalshTape.SliceScore CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

structure Task where
  ar : Archive
  b : ℕ
  delta : X (degree ar)
  left : X ar.p.w
  right : X ar.p.w
def H (p : Task) := ChooseSlice.hdr p.ar
def B (p : Task) := mask (degree p.ar) p.b
def D (p : Task) := ShiftVector.bytes p.delta
def L (p : Task) := ShiftVector.bytes p.left
def R (p : Task) := ShiftVector.bytes p.right
def tag_ (p : Task) := Files.pair (H p) (Files.pair (B p) (Files.pair (D p) (Files.pair (L p) (R p))))
def leftValue (p : Task) (u : X (degree p.ar)) := FieldOrder.predicate p.ar.p (TranslatedPoint.T p.ar p.b (u+p.delta)+p.left)
def rightValue (p : Task) (u : X (degree p.ar)) := FieldOrder.predicate p.ar.p (TranslatedPoint.T p.ar p.b u+p.right)
def sameAt (p : Task) (j : ℕ) := decide (leftValue p (character (degree p.ar) j)=rightValue p (character (degree p.ar) j))
def sofar (p : Task) : ℕ→Bool
  | 0 => true
  | j+1 => sofar p j && sameAt p j
def q (p : Task) := 2^degree p.ar
def verdict (p : Task) := sofar p (q p)
def pos (p : Task) (j : ℕ) := mask (degree p.ar) j
def state (p : Task) (j : ℕ) := Files.pair (tag_ p) (Files.pair (pos p j) [sofar p j])

theorem iff_all (p : Task) : verdict p=true ↔ ∀u,leftValue p u=rightValue p u := by
  have all_ (j : ℕ) : sofar p j=true ↔ ∀i<j,sameAt p i=true := by
    induction j with
    | zero => simp [sofar]
    | succ j ih =>
      rw [sofar,Bool.and_eq_true,ih]
      exact ⟨fun h i hi=>by by_cases e:i=j;exact e ▸ h.2;exact h.1 i (by omega),
        fun h=>⟨fun i hi=>h i (by omega),h j (Nat.lt_succ_self _)⟩⟩
  rw [verdict,all_]
  constructor
  · intro scanned u
    obtain ⟨i,rfl⟩ := (enumerate (degree p.ar)).surjective u
    exact decide_eq_true_iff.mp (scanned i.val i.isLt)
  · intro h i _;exact decide_eq_true (h _)

abbrev Job := Σp : Task,Fin (q p)
def src (v : Job) := TraceClock.from_ q state v
def target (v : Job) := TraceClock.into q state v
def piece (v : Job) := tag_ v.1
def cursor (v : Job) := pos v.1 v.2.val
def flag (v : Job) := sofar v.1 v.2.val

theorem and_ {α : Type} {s : α→Word} {p r : α→Bool} (l : Prints s (fun x=>[p x])) (h : Prints s (fun x=>[r x])) :
    Prints s (fun x=>[p x && r x]) :=
  (NativeDfsLeaf.MaskFile.choose l h (constant s [false])).congr (fun x=>by cases p x <;> rfl)
theorem equal_ {α : Type} {s : α→Word} {p r : α→Bool} (l : Prints s (fun x=>[p x])) (h : Prints s (fun x=>[r x])) :
    Prints s (fun x=>[decide (p x=r x)]) := by
  have neg := NativeDfsLeaf.MaskFile.choose h (constant s [false]) (constant s [true])
  exact (NativeDfsLeaf.MaskFile.choose l h neg).congr (fun x=>by cases p x <;> cases r x <;> rfl)

theorem pieces {α : Type} {s : α→Word} (a : α→Task) (got : Prints s (tag_∘a)) :
    Prints s (H∘a) ∧ Prints s (B∘a) ∧ Prints s (D∘a) ∧ Prints s (L∘a) ∧ Prints s (R∘a) := by
  let lr := fun x=>Files.pair (L (a x)) (R (a x))
  let dlr := fun x=>Files.pair (D (a x)) (lr x)
  let bdlr := fun x=>Files.pair (B (a x)) (dlr x)
  have p := got.then_ (snd_ (H∘a) bdlr)
  have s_ := p.then_ (snd_ (B∘a) dlr)
  have last := s_.then_ (snd_ (D∘a) lr)
  exact ⟨got.then_ (fst_ (H∘a) bdlr),p.then_ (fst_ (B∘a) dlr),s_.then_ (fst_ (D∘a) lr),
    last.then_ (fst_ (L∘a) (R∘a)),last.then_ (snd_ (L∘a) (R∘a))⟩

theorem worker : Prints src target := by
  let st := fun x : Job=>state x.1 x.2.val
  let rest := fun x : Job=>Files.pair (cursor x) [flag x]
  have source := dropOne (fun _ : Job=>false) st
  have shared := source.then_ (fst_ piece rest)
  have pair := source.then_ (snd_ piece rest)
  have raw := pair.then_ (fst_ cursor (fun x=>[flag x]))
  have old := pair.then_ (snd_ cursor (fun x=>[flag x]))
  let ar := fun x : Job=>x.1.ar
  let b := fun x : Job=>x.1.b
  let v := fun x : Job=>character (degree (ar x)) x.2.val
  obtain ⟨head,bits,delta,left,right⟩ := pieces Sigma.fst shared
  have v_ : Prints src (fun x=>ShiftVector.bytes (v x)) := raw.congr (fun x=>(ShiftVector.digits ..).symm)
  have va := ShiftVector.add v_ delta
  have l := TranslatedPoint.eval_ ar b (fun x=>v x+x.1.delta) (fun x=>x.1.left) head bits va left
  have r := TranslatedPoint.eval_ ar b v (fun x=>x.1.right) head bits v_ right
  have flag_ := and_ old (equal_ l r)
  let stop_ := fun x : Job=>decide (x.2.val+1=q x.1)
  let next := fun x : Job=>pos x.1 (x.2.val+1)
  have advance : Prints src (fun x=>stop_ x::next x) := raw.then_
    (advanced.reindex (fun x : Job=>(⟨degree x.1.ar,x.2.val,x.2.isLt⟩ : Cursor)))
  exact (advance.then_ (takeBit stop_ next)).append (shared.both ((advance.then_ (dropOne stop_ next)).both flag_))

theorem file : TraceClock.Runs tag_ (fun p=>[verdict p]) q := by
  obtain ⟨_,bs,_,_,_⟩ := pieces id (copy tag_)
  have d : Prints tag_ (fun p=>tally (degree p.ar)) := bs.length_.congr (fun p=>congrArg tally (NativeDfsLeaf.MaskFile.size ..))
  have init : Prints tag_ (fun p=>state p 0) := (copy tag_).both ((BinaryModulus.Physical.Slice.zeros d).both (constant tag_ [true]))
  let final_ := fun p=>state p (q p)
  let cur := fun p=>pos p (q p)
  let ans := fun p=>[verdict p]
  have read_ : Prints final_ ans := (snd_ tag_ (fun p=>Files.pair (cur p) (ans p))).then_ (snd_ cur ans)
  have size_ (p : Task) (j : ℕ) (_ : j≤q p) : (state p j).length≤6*((tag_ p).length+1)^1 := by
    have k_ : degree p.ar≤(tag_ p).length := by
      simp only [tag_,B,NativeDfsLeaf.Product.pair_size,NativeDfsLeaf.MaskFile.size];omega
    simp only [state,pos,List.length_cons,List.length_nil,pow_one,NativeDfsLeaf.Product.pair_size,NativeDfsLeaf.MaskFile.size];omega
  obtain ⟨M,o,A,e,checked⟩ := TraceClock.repeated tag_ ans q (fun _=>1) state (fun p=>Nat.two_pow_pos _) (fun _=>Nat.zero_lt_one)
    6 1 size_ init read_ (TraceClock.ordinary worker)
  exact ⟨M,o,A,e,fun p=>by simpa only [Nat.mul_one] using checked p⟩

end Paper7.NormalBarrier.QuotientRecovery.TranslatedTest

#print axioms Paper7.NormalBarrier.QuotientRecovery.TranslatedTest.file
#print axioms Paper7.NormalBarrier.QuotientRecovery.TranslatedTest.iff_all
