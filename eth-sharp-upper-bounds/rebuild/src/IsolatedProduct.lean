import RestrictionBridge
import Paper7.NativeDfsArchiveIndex

/-! Each test is an isolated left vertex. The actual original direct
machine sees exactly one empty spin mask, reads the archive row indexed
by its real vertex bits, calls the proved per-test finite difference,
and multiplies the returned standard jets. A shared prepared tracked
bank, exact selected masks, and original term rows are source data. -/
noncomputable section
set_option maxHeartbeats 1250000
namespace SharpETH.Compact.IsolatedProduct
open Paper7
open scoped BigOperators
open NativeDfsActive NativeDfsLeaf NativeDfsLeaf.OwnerFile
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.Archive
open NativeDfsNetwork.Directory.Creation
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open PermissionCoordinateInput

structure Item where
  w : ℕ
  terms : List (Finset (Fin w))
  selected : Finset (Fin w)

def Item.mono (a : Item) := (MonomialScan.query a.terms a.selected).file

structure Job where
  n : ℕ
  p : ℕ
  d : ℕ
  Y : ℕ
  items : Fin n → Item
  fits : ∀ i, (items i).terms.length≤Y

def Job.local (a : Job) (i : Fin a.n) : RestrictionBridge.Job :=
  ⟨(a.items i).w,(a.items i).terms,(a.items i).selected,a.p,a.d,a.Y,a.fits i⟩

def Job.bank (a : Job) := (TrackedLocalCall.archive a.p a.d a.Y ⟨0,Nat.zero_lt_succ _⟩).bank

def Job.tail (a : Job) :=
  Files.pair (tally a.p) (Files.pair (tally (a.d+1)) (Files.pair (tally (a.Y+1)) a.bank))

def Job.width (a : Job) := originWidth a.n 0

def Job.payload (a : Job) (j : ℕ) : List Bool :=
  if h : j<a.n then (a.items ⟨j,h⟩).mono else []

def Job.frames (a : Job) := NativeDfsControl.Archive.frames a.width a.n a.payload
def Job.desc (a : Job) := Files.pair (book a.frames) a.tail
def Job.source (a : Job) := Files.pair (tally a.n) (Files.pair (tally a.p) (Files.pair (tally (a.d+1)) a.desc))

def Job.graph (a : Job) : OriginalGraph where
  E := 0
  V := a.n
  H := 0
  x := Fin.elim0
  y := Fin.elim0
  Y := Fin.elim0
  X := Fin.elim0
  s := 0
  delta := 0
  p := a.p
  ell := a.d+1
  descriptor := a.desc

def Job.valueAt (a : Job) (i : Fin a.n) : Jet a.p (a.d+1) :=
  Paper7.MainDifferences.diff (a.items i).selected
    (fun T => trackJet a.p a.d (monomialCount (a.items i).terms T : ℤ))

def Job.value (a : Job) : Jet a.p (a.d+1) := ∏ i, a.valueAt i
def Job.out (a : Job) := words a.p (a.d+1) (finiteReads a.p (a.d+1) a.value)

def Job.factor (a : Job) : Fin (a.graph.V+a.graph.H)→List Bool→Jet a.p (a.d+1) :=
  fun i _ => a.valueAt (Fin.cast (Nat.add_zero a.n) i)

def Job.job (a : Job) : NativeDfsActive.Direct.Problem := localJob a.graph a.factor

theorem cap (a : Job) : a.n ≤ 2^a.width := by
  have w : a.n≤a.width := by
    change a.n≤7*a.n+24*0+1
    omega
  exact (Nat.lt_two_pow_self (n:=a.n)).le.trans (Nat.pow_le_pow_right (by decide) w)

theorem no_ports (a : Job) (σ : Fin 0→Bool) (i : Fin (a.graph.V+a.graph.H)) :
    (Query.mk a.job.geom σ i).ports=[] := by
  have h := combined_port a.job.geom (fun _ bits => bits) σ i
  change rowEntry a.graph.x a.graph.y (fun _ bits=>bits) (fun _ bits=>bits) σ i = _ at h
  rw [← h]
  refine Fin.addCases (fun l=>?_) (fun r=>?_) i
  · rw [rowEntry,Fin.addCases_left]
    rfl
  · exact Fin.elim0 r

theorem original_value (a : Job) : a.job.original=a.value := by
  unfold Job.job
  rw [localJob_mask_sum]
  change (∑ i ∈ Finset.range (2^0), _) = _
  simp only [pow_zero,Finset.range_one,Finset.sum_singleton,Fin.prod_univ_add]
  change (∏ i : Fin a.n, _) * (∏ j : Fin 0, _) = _
  simp only [Fin.prod_univ_zero,mul_one]
  apply Finset.prod_congr rfl
  intro i _
  rw [rowEntry,Fin.addCases_left]
  change a.valueAt (Fin.cast (Nat.add_zero a.n) (Fin.castAdd a.graph.H i)) = a.valueAt i
  exact congrArg a.valueAt (Fin.ext rfl)

theorem empty_value (a : Job) (h : a.n=0) : a.value=1 := by
  unfold Job.value
  have h0 : IsEmpty (Fin a.n) := ⟨fun i=> by have := i.isLt; omega⟩
  letI : IsEmpty (Fin a.n) := h0
  simp

theorem printed : Prints Job.source (fun a => a.graph.source) := by
  let s := copy Job.source
  have fields (i:Fin 7) : Prints Job.source (fun a => tally (a.graph.fields i)) := by
    fin_cases i
    · exact constant Job.source []
    · exact s.first
    · exact constant Job.source []
    · exact constant Job.source []
    · exact constant Job.source []
    · exact s.second.first
    · exact s.second.second.first
  exact (tuple_written Job.source (fun a=>a.graph.fields) fields).both
    ((constant Job.source []).both s.second.second.second)

structure Ref where
  a : Job
  i : Fin a.n

def Ref.combined (x : Ref) : Fin (x.a.graph.V+x.a.graph.H) :=
  Fin.cast (Nat.add_zero x.a.n).symm x.i

def Ref.source (x : Ref) := x.a.job.ask x.combined []

def Ref.payload (x : Ref) := x.a.local x.i

def Ref.out (x : Ref) := x.payload.out

theorem prepare : Prints Ref.source (fun x => x.payload.source) := by
  let s := copy Ref.source
  let key := s.second.first
  let bankFile := s.first.first
  let tail := s.first.second
  let ask := key.both bankFile
  let keys := fun a : Ref => FiniteThreshold.digits a.a.width a.i.val
  have read : Prints (fun a : Ref => Files.pair (List.ofFn (keys a)) (book a.a.frames))
      (fun a => read_ (keys a) a.a.frames) :=
    read_book (fun a : Ref => a.a.width) keys (fun a=>a.a.frames)
  have one : Prints Ref.source (fun x => (x.a.items x.i).mono) := by
    apply (ask.then_ read).congr
    intro x
    rw [show read_ (keys x) x.a.frames=(x.a.payload x.i.val) from
      slot x.a.width x.a.n x.i.val x.a.payload x.i.isLt (cap x.a),
      Job.payload,dif_pos x.i.isLt]
  exact one.both tail

theorem exact_local (x : Ref) : x.out = words x.a.p (x.a.d+1)
    (finiteReads x.a.p (x.a.d+1) (x.a.factor x.combined [])) := by
  unfold Ref.out Ref.payload Job.factor
  have tag : Fin.cast (Nat.add_zero x.a.n) x.combined = x.i := Fin.ext rfl
  rw [tag]
  rfl

def requestSize (a : Job) :=
  2*a.desc.length+2*a.width+2

theorem ref_size (x : Ref) : x.source.length=requestSize x.a := by
  unfold Ref.source NativeDfsActive.Direct.Problem.ask requestSize
  rw [Product.pair_size,Product.pair_size,CircuitEncoding.Code.field_length]
  change 2*x.a.desc.length+(2*x.a.width+0+1)+1 = _
  omega

def qmax (a : Job) : ℕ := Finset.univ.sup (fun i => (a.items i).selected.card)

theorem max_ (x : Ref) : x.payload.selected.card≤qmax x.a :=
  Finset.le_sup (f:=fun i=>(x.a.items i).selected.card) (Finset.mem_univ x.i)

#print axioms no_ports
#print axioms original_value
#print axioms empty_value
#print axioms printed
#print axioms prepare
#print axioms exact_local
#print axioms ref_size
#print axioms max_
theorem source_sizes (x : Job) :
    x.n≤x.source.length ∧ x.p≤x.source.length ∧ x.d+1≤x.source.length ∧
      x.desc.length≤x.source.length := by
  unfold Job.source
  simp only [Product.pair_size,tally,List.length_replicate]
  omega

theorem request_bound (x : Ref) :
    x.source.length+1 ≤ 18*(x.a.source.length+1) := by
  rw [ref_size]
  have sz := source_sizes x.a
  change 2*x.a.desc.length+2*(7*x.a.n+24*0+1)+2+1 ≤ _
  omega

theorem out_bound (x : Job) : x.out.length≤(x.source.length+1)^2 := by
  obtain ⟨_,hp,hd,_⟩ := source_sizes x
  rw [Job.out,PermissionCoordinateInput.bytes,pow_two]
  exact Nat.mul_le_mul (Nat.le_succ_of_le hd) (Nat.le_succ_of_le hp)

theorem uniform_valid :
    ∃ D : Decider, ∃ o : Fin D.k, ∃C e : ℕ, ∀ a : Job,
      let P := C*(a.source.length+1)^e
      a.job.valid D o ((2^qmax a+1)*P) P := by
  obtain ⟨L,l,A,ae,run⟩ := RestrictionBridge.executed
  obtain ⟨H,h,sizes⟩ := prepare.size_bound
  have after_ : Prints (fun x : Ref => Files.pair x.out x.source) Ref.out :=
    (copy (fun x : Ref => Files.pair x.out x.source)).first
  obtain ⟨D,o,B,be,wrapped⟩ := callback prepare after_ L l
  let S := fun n => B*(18*(n+1)+(n+1)^2+1)^be
  let T := fun n => A*(H*(18*(n+1))^h+1)^ae
  have pp : PolyBound (fun n => S n+T n) := by
    dsimp only [S,T]
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨C,e,limit⟩ := pp
  refine ⟨D,o,C,e,?_⟩
  intro a
  dsimp only
  intro σ i
  let x : Ref := ⟨a,Fin.cast (Nat.add_zero a.n) i⟩
  let P := C*(a.source.length+1)^e
  let r := 2^qmax a+1
  have port : (Query.mk a.job.geom σ i).ports=[] := no_ports a σ i
  change ∃t≤r*P, FileCall.Returns D o
    (Fields.word (a.job.ask i (Query.mk a.job.geom σ i).ports))
    (Fields.word (words a.p (a.d+1) (a.job.entry i (Query.mk a.job.geom σ i).ports))) t P
  rw [port]
  have tag : x.combined=i := Fin.ext rfl
  have eqSrc : x.source=a.job.ask i [] := by unfold Ref.source;rw [tag]
  have eqOut : x.out=words a.p (a.d+1) (a.job.entry i []) := by
    rw [exact_local,tag]
    rfl
  obtain ⟨t,ht,ok⟩ := run x.payload
  obtain ⟨u,hu,done_⟩ := wrapped x t _ ok
  let n := a.source.length
  have as_ : x.source.length+1≤18*(n+1) := request_bound x
  have leftLen : x.payload.source.length+1≤H*(18*(n+1))^h+1 :=
    Nat.add_le_add_right ((sizes x).trans (Nat.mul_le_mul_left H (Nat.pow_le_pow_left as_ h))) 1
  have timeBase : A*(x.payload.source.length+1)^ae≤T n :=
    Nat.mul_le_mul_left A (Nat.pow_le_pow_left leftLen _)
  have yLen : x.out.length≤(n+1)^2 := by
    rw [Ref.out,RestrictionBridge.Job.out,PermissionCoordinateInput.bytes,pow_two]
    obtain ⟨_,hp,hd,_⟩ := source_sizes a
    exact Nat.mul_le_mul (Nat.le_succ_of_le hd) (Nat.le_succ_of_le hp)
  have cover : B*(x.source.length+x.out.length+1)^be≤S n := Nat.mul_le_mul_left B
    (Nat.pow_le_pow_left (by omega) be)
  have timeR : t≤r*T n := ht.trans (Nat.mul_le_mul
    (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (max_ x)) 1) timeBase)
  have setup : B*(x.source.length+x.out.length+1)^be≤r*S n :=
    cover.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have clock := Nat.add_le_add setup timeR
  rw [← Nat.mul_add] at clock
  have within : S n+T n≤P := limit n
  rw [←eqSrc,←eqOut]
  refine ⟨u,hu.trans (clock.trans (Nat.mul_le_mul_left r within)),?_⟩
  exact space_mono done_ ((Nat.add_le_add cover timeBase).trans within)

theorem executed :
    ∃Z : Decider,∃o : Fin Z.k,∃K k : ℕ,∀ a : Job,
      let P := K*(a.source.length+1)^k
      ∃ t≤(2^qmax a+1)*P, FileCall.Returns Z o
        (Fields.word a.source) (Fields.word a.out) t P := by
  obtain ⟨D,o,C,c,ready⟩ := uniform_valid
  obtain ⟨R,r,B,b,run⟩ := NativeDfsActive.Direct.ordinary D o
  obtain ⟨H,h,sz⟩ := printed.size_bound
  have after_ : Prints (fun a : Job => Files.pair a.out a.source) Job.out :=
    (copy (fun a : Job => Files.pair a.out a.source)).first
  obtain ⟨Z,z,A,ae,wrap⟩ := callback printed after_ R r
  let S := fun n => A*(n+(n+1)^2+1)^ae
  let G := fun n => B*(H*(n+1)^h+1)^b
  let P := fun n => C*(n+1)^c
  let cost := fun n => S n + 2*(G n+784*(n+1)*P n)+256*P n
  have poly : PolyBound cost := by
    dsimp only [cost,S,G,P]
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨K,k,bound⟩ := poly
  refine ⟨Z,z,K,k,?_⟩
  intro a
  let n := a.source.length
  let Rn := (2^qmax a+1)
  let U := K*(n+1)^k
  obtain ⟨t,ht,full⟩ := run a.job (Rn*P n) (P n) (ready a)
  rw [native_reply_words,original_value] at full
  have done_ : FileCall.Returns R r (Fields.word a.graph.source) (Fields.word a.out) t
      (B*(a.graph.source.length+1)^b + 256*P n) := full
  obtain ⟨u,hu,final⟩ := wrap a t _ done_
  have setup : A*(n+a.out.length+1)^ae≤S n := Nat.mul_le_mul_left A
    (Nat.pow_le_pow_left (by have hsz : a.out.length≤(n+1)^2 := out_bound a;omega) _)
  have root : B*(a.graph.source.length+1)^b≤G n := Nat.mul_le_mul_left B
    (Nat.pow_le_pow_left (Nat.add_le_add_right (sz a) 1) _)
  have big : S n≤Rn*S n := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have grad : G n≤Rn*G n := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  obtain ⟨an,_,_,_⟩ := source_sizes a
  have edges : t≤2*(B*(a.graph.source.length+1)^b + 784*(a.n+1)*(Rn*P n)) := by
    have q := ht
    change t≤(2^0+1)*(B*(a.graph.source.length+1)^b+784*(a.n+0+1)*(Rn*P n)) at q
    exact q
  have term1 : 784*(a.n+1)*(Rn*P n) ≤ Rn*(784*(n+1)*P n) := by
    calc
      _ ≤ 784*(n+1)*(Rn*P n) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 784 (Nat.add_le_add_right an 1))
      _ = _ := by ring
  have edgeUpper := edges.trans (Nat.mul_le_mul_left 2 (Nat.add_le_add (root.trans grad) term1))
  have clock : u≤Rn*(S n+2*(G n+784*(n+1)*P n)) := by
    have q := hu.trans (Nat.add_le_add (setup.trans big) edgeUpper)
    have balance : Rn*S n+2*(Rn*G n+Rn*(784*(n+1)*P n)) =
        Rn*(S n+2*(G n+784*(n+1)*P n)) := by ring
    exact q.trans_eq balance
  have pay := bound n
  change S n+2*(G n+784*(n+1)*P n)+256*P n≤U at pay
  refine ⟨u,clock.trans (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_add_right ..) pay)),?_⟩
  apply space_mono final
  change A*(n+a.out.length+1)^ae+(B*(a.graph.source.length+1)^b+256*P n)≤U
  omega

#print axioms uniform_valid
#print axioms executed

end SharpETH.Compact.IsolatedProduct