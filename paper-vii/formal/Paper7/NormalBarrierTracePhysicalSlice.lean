import Paper7.NormalBarrierTracePhysicalPredicate
import Paper7.NormalBarrierModulusPhysicalOriginal

/-! A slice keeps the fixed field word B, the original circuit, a
k-bit cursor for A, and a (k+1)-bit exact acceptance counter. All
point requests are assembled from these actual state files. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical.Slice
open QuadraticVerifier QuotientRecovery.BinaryBasis RankReduction.Tape
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.MaskFile
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages CircuitEncoding
structure Context where
  d:ℕ
  w:ℕ
  C:Circuit (Fin w)
  m:Row (d+1)
  b:Row (d+1)
def width (p:Context):=p.d+1
def tag_ (p:Context):Word:=Files.pair (ExplicitFile.word p.C)
  (Files.pair (tally p.w) (Files.pair (RawTape.bits p.m) (RawTape.bits p.b)))
def query (p:Context) (j:ℕ):Predicate.Job:=
  ⟨⟨p.d,p.w,p.m,p.b,ModulusScan.digits (width p) j⟩,p.C⟩
def sample (p:Context) (j:ℕ):Bool:=p.C.eval (Predicate.coordinates (query p j))
def count (p:Context):ℕ→ℕ
  | 0=>0
  | j+1=>if sample p j then count p j+1 else count p j
theorem count_le (p:Context) (j:ℕ):count p j≤j:=by
  induction j with
  | zero=>exact le_rfl
  | succ j ih=>rw [count];split <;>omega
def state (p:Context) (j:ℕ):Word:=Files.pair (tag_ p) (Files.pair (mask (width p) j) (mask (width p+1) (count p j)))
structure Job where
  p:Context
  j:ℕ
  valid:j<2^width p
def src (a:Job):Word:=false::state a.p a.j
def cur (a:Job):Word:=mask (width a.p) a.j
def acc (a:Job):Word:=mask (width a.p+1) (count a.p a.j)
def output (a:Job):Word:=decide (a.j+1=2^width a.p)::state a.p (a.j+1)
structure Read where
  frame_:Prints src (fun a=>tag_ a.p)
  cursor:Prints src cur
  result:Prints src acc
theorem read_:Read:=by
  let f:=fun a:Job=>tag_ a.p;let cs:=fun a:Job=>Files.pair (cur a) (acc a)
  have start:=dropOne (fun _:Job=>false) (fun a=>state a.p a.j)
  have both:Prints src cs:=start.then_ (snd_ f cs)
  exact ⟨start.then_ (fst_ f cs),both.then_ (fst_ cur acc),both.then_ (snd_ cur acc)⟩
theorem verdict:Prints src (fun a=>[sample a.p a.j]):=by
  let g:=fun a:Job=>ExplicitFile.word a.p.C
  let W:=fun a:Job=>tally a.p.w
  let M:=fun a:Job=>RawTape.bits a.p.m
  let B:=fun a:Job=>RawTape.bits a.p.b
  let MB:=fun a:Job=>Files.pair (M a) (B a)
  let rest:=fun a:Job=>Files.pair (W a) (MB a)
  have code:=read_.frame_.then_ (fst_ g rest)
  have attachment:=read_.frame_.then_ (snd_ g rest)
  have wfile:=attachment.then_ (fst_ W MB)
  have mbfile:=attachment.then_ (snd_ W MB)
  have mm:=mbfile.then_ (fst_ M B);have bb:=mbfile.then_ (snd_ M B)
  have kfile:Prints src (fun a=>tally (width a.p)):=mm.length_.congr (fun a=>congrArg tally (RawTape.bits_length a.p.m))
  have aa:Prints src (fun a=>RawTape.bits (ModulusScan.digits (width a.p) a.j)):=
    read_.cursor.congr (fun a=>(ModulusScan.Search.packed_bits _ a.j).symm)
  let point:=fun a:Job=>(query a.p a.j).point
  have knobs (i:Fin 2):Prints src (fun a=>tally (Probe.v (point a) i)):=by
    fin_cases i
    · exact kfile
    · exact wfile
  have pr:Prints src (fun a=>Probe.source (point a)):=
    Files.frame src (by decide:2≤252) (fun a=>Probe.v (point a)) (fun a=>Probe.payload (point a)) knobs
      (mm.append (bb.append aa))
  exact (code.both pr).then_ (Predicate.file.reindex (fun a:Job=>query a.p a.j))

theorem one_step:Prints src output:=by
  let last_:=fun a:Job=>decide (a.j+1=2^width a.p)
  let next_:=fun a:Job=>mask (width a.p) (a.j+1)
  have moving:Prints src (fun a=>last_ a::next_ a):=read_.cursor.then_
    (advanced.reindex (fun a:Job=>(⟨width a.p,a.j,a.valid⟩:Cursor)))
  have safe (a:Job):count a.p a.j<2^(width a.p+1):=by
    have hi:count a.p a.j<2^(width a.p):=(count_le ..).trans_lt a.valid
    exact hi.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  let over:=fun a:Job=>decide (count a.p a.j+1=2^(width a.p+1))
  let plus:=fun a:Job=>mask (width a.p+1) (count a.p a.j+1)
  have inc:Prints src plus:=(read_.result.then_ (advanced.reindex
    (fun a:Job=>(⟨width a.p+1,count a.p a.j,safe a⟩:Cursor)))).then_ (dropOne over plus)
  have nextsum:Prints src (fun a=>mask (width a.p+1) (count a.p (a.j+1))):=
    (choose verdict inc read_.result).congr (fun a=>by cases h:sample a.p a.j <;>simp [count,h,acc,plus])
  exact (moving.then_ (takeBit last_ next_)).append (read_.frame_.both ((moving.then_ (dropOne last_ next_)).both nextsum))
end Paper7.NormalBarrier.BinaryModulus.Physical.Slice
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.Slice.verdict
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.Slice.one_step

