import Paper7.CircuitLanguageDecoderWitness

/-! One fixed ordinary verifier unpacks a short-description certificate,
runs the original arbitrary decoded-word machine on a protected copy,
prepares its original verifier input and runs that verifier. -/
namespace Paper7.CircuitLanguages.Preparation.Decoder
open Relativized Counter ReductionLanguages WordSimulation.MultiTape

structure Reader where
  device : Decider
  output : Fin device.k
  value : Input→Input
  coeff : ℕ
  degree : ℕ
  reads : PrintsWithin device output value (fun n=>coeff*(n+1)^degree)

def Reader.time (U : Reader) (n : ℕ) := U.coeff*(n+1)^U.degree
def Reader.room (U : Reader) (n : ℕ) := n+U.time n
def Reader.word (U : Reader) (q : Word) := Fields.bits (U.value (Fields.word q))
theorem Reader.time_mono (U : Reader) : Monotone U.time :=
  fun _ _ h=>Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) _)
theorem Reader.room_mono (U : Reader) : Monotone U.room := fun _ _ h=>Nat.add_le_add h (U.time_mono h)
theorem Reader.word_le (U : Reader) (q : Word) : (U.word q).length≤U.room q.length := by
  have h:=size (show At U.device U.output (Fields.word q) (U.value (Fields.word q)) (U.time q.length) from U.reads (Fields.word q))
  simpa only [Reader.word,Fields.bits,List.length_ofFn,Reader.room] using h

def extracted (U : Reader) := call project (port 1) U.device
def extractedPort (U : Reader) : Fin (extracted U).k := slot (port 1) U.output
def headerDevice (U : Reader) := PairMedia.pack (extracted U) (extractedPort U)
def headerPort (U : Reader) : Fin (headerDevice U).k := PairMedia.port (extracted U) (extractedPort U)
def prepare (U : Reader) (c p : ℕ) := call (headerDevice U) (headerPort U) (warm (clip c p))
def preparedPort (U : Reader) (c p : ℕ) : Fin (prepare U c p).k := slot (headerPort U) (port 10)
def verify (U : Reader) (c p : ℕ) (V : Verifier) := call (prepare U c p) (preparedPort U c p) V.decider
def totalDevice (U : Reader) (c p : ℕ) (V : Verifier) := call (warm Normalizer.program) (port 1) (verify U c p V)

def headerFee (U : Reader) (N : ℕ) := 3*N+5+1+(3*N+6+1+U.time N)+1+PairMedia.fee (U.room N) N
def count (c p a : ℕ) := c*(a+1)^p
def order (p a : ℕ) := (p+1)*(10*(a+1)+6)*(a+1)^p
def lengthFee (c p a : ℕ) := WitnessLength.seedCost 0 a+(order p a+(1+c*(7*(a+1)^p+2)))
def clipLimit (c p a N : ℕ) := (2*a+2)+1+(2*N+2)+1+lengthFee c p a+1+count c p a
def fileSize (c p a : ℕ) := 2*a+1+count c p a
def prepPrice (U : Reader) (c p N : ℕ) := headerFee U N+1+
  (clipLimit c p (U.room N) N+fileSize c p (U.room N)+4)
def verPrice (U : Reader) (c p : ℕ) (V : Verifier) (N : ℕ) := prepPrice U c p N+1+
  V.coefficient*(fileSize c p (U.room N)+1)^V.degree
def totalPrice (U : Reader) (c p : ℕ) (V : Verifier) (N : ℕ) := (4*N+5+(2*N+1)+4)+1+verPrice U c p V (2*N+1)

theorem header_run (U : Reader) (q y : Word) (N : ℕ) (small : (Tagged.pairWord q y).length≤N) :
    At (headerDevice U) (headerPort U) (Fields.word (Tagged.pairWord q y)) (Fields.word (nested (U.word q) q y)) (headerFee U N) := by
  let x:=Fields.word (Tagged.pairWord q y)
  let z:=U.value (Fields.word q)
  have qn : q.length≤N:=by simp [Tagged.pairWord,Fields.unary] at small;omega
  have room := (U.word_le q).trans (U.room_mono qn)
  have sizeZ : z.1≤U.room N:=by simpa only [Reader.word,Fields.bits,List.length_ofFn,z] using room
  have read_ : At U.device U.output (Fields.word q) z (U.time q.length):=U.reads (Fields.word q)
  have P:=packed (thenAt (projected q y) read_)
  rw [Fields.bits_word] at P
  obtain ⟨t,le,ok,head,file⟩:=P
  refine ⟨t,le.trans ?_,ok,head,file⟩
  unfold headerFee PairMedia.fee
  change 3*(Tagged.pairWord q y).length+5+1+(3*q.length+6+1+U.time q.length)+1+(5*z.1+2*(Tagged.pairWord q y).length+6)≤_
  have clk:=U.time_mono qn
  gcongr

theorem prep_run (U : Reader) (c p : ℕ) (q y : Word) (N : ℕ) (small : (Tagged.pairWord q y).length≤N) :
    At (prepare U c p) (preparedPort U c p) (Fields.word (Tagged.pairWord q y)) (Fields.word (result c p (U.word q) y)) (prepPrice U c p N) := by
  let a:=(U.word q).length
  have qn : q.length≤N:=by simp [Tagged.pairWord,Fields.unary] at small;omega
  have an : a≤U.room N:=(U.word_le q).trans (U.room_mono qn)
  have clk : PowerCounter.clock (a+1) p≤order p (U.room N) :=
    (PowerCounter.clock_bound (a+1) p (by omega)).trans (by unfold order;gcongr)
  have amt : count c p a≤count c p (U.room N):=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right an 1) _)
  have lf : WitnessLength.time 0 a c p≤lengthFee c p (U.room N) := by
    unfold WitnessLength.time lengthFee WitnessLength.seedCost;gcongr
  obtain ⟨t,le,ok,head,file⟩:=thenAt (header_run U q y N small) (clip_real (U.word q) q y c p)
  refine ⟨t,le.trans ?_,ok,head,file⟩
  rw [result_length]
  change headerFee U N+1+(clipFee c p a q.length+(2*a+1+count c p a)+4)≤_
  unfold clipFee prepPrice clipLimit fileSize
  gcongr
  exact amt

theorem verified (U : Reader) (c p : ℕ) (V : Verifier) (q y : Word) (N : ℕ) (small : (Tagged.pairWord q y).length≤N) :
    let x:=Fields.word (Tagged.pairWord q y)
    let M:=verify U c p V
    ∃t≤verPrice U c p V N,let C:=run M.machine (M.initial x) t
      M.stopped C ∧ (C.register M.accept=true ↔ Accepts V.decider (Fields.word (result c p (U.word q) y))) := by
  let x:=Fields.word (Tagged.pairWord q y)
  let a:=U.word q
  let z:=result c p a y
  obtain ⟨t,lt,prepared,head,file⟩:=prep_run U c p q y N small
  obtain ⟨u,lu,done,ok⟩:=accepts_clock V.decider _ V.halts (Fields.word z)
  obtain ⟨s,ls,halt,correct⟩:=called (prepare U c p) (preparedPort U c p) V.decider x z t u prepared head file done
  have qn : q.length≤N:=by simp [Tagged.pairWord,Fields.unary] at small;omega
  have smallA : a.length≤U.room N:=(U.word_le q).trans (U.room_mono qn)
  have bytes : (Fields.word z).1≤fileSize c p (U.room N) := by
    change (result c p a y).length≤_
    rw [result_length];unfold fileSize count;gcongr
  have price:=lu.trans (Nat.mul_le_mul_left V.coefficient (Nat.pow_le_pow_left (Nat.add_le_add_right bytes 1) V.degree))
  exact ⟨s,ls.trans (Nat.add_le_add (Nat.add_le_add_right lt 1) price),halt,(congrArg (fun b:Bool=>b=true) correct).to_iff.trans ok⟩

theorem ordinary (U : Reader) (c p : ℕ) (V : Verifier) (x : Input) (q y : Word) (eq : Normalizer.norm (Fields.bits x)=Tagged.pairWord q y) :
    let M:=totalDevice U c p V
    ∃t≤totalPrice U c p V x.1,let C:=run M.machine (M.initial x) t
      M.stopped C ∧ (C.register M.accept=true ↔ Accepts V.decider (Fields.word (result c p (U.word q) y))) := by
  obtain ⟨s,path,bytes⟩:=Normalizer.printed x (fun _=>false)
  obtain ⟨t,lt,start,head,copy⟩:=warmed path
  rw [bytes,eq] at copy
  have len : (Normalizer.norm (Fields.bits x)).length=2*x.1+1:=by simp [Normalizer.norm,Fields.bits];omega
  rw [bytes,len] at lt
  obtain ⟨u,lu,done,ok⟩:=verified U c p V q y (2*x.1+1) (eq ▸ len.le)
  obtain ⟨v,lv,halt,accept⟩:=called (warm Normalizer.program) (port 1) (verify U c p V) x (Tagged.pairWord q y) t u
    start head copy done
  exact ⟨v,lv.trans (Nat.add_le_add (Nat.add_le_add_right lt 1) lu),halt,(congrArg (fun b:Bool=>b=true) accept).to_iff.trans ok⟩

end Paper7.CircuitLanguages.Preparation.Decoder
#print axioms Paper7.CircuitLanguages.Preparation.Decoder.ordinary
