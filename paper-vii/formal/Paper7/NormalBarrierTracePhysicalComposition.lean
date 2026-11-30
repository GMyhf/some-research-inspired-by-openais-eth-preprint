import Paper7.NormalBarrierTracePhysicalCountFile
import Paper7.NormalBarrierModulusPhysicalOriginal

/-! Generate the monic field polynomial on its real input degree, store
the field with the original Boolean circuit, and then run the complete
trace scanner. The field search and voting clocks are added. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical.Original
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.MaskFile
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open QuadraticVerifier QuotientRecovery.BinaryBasis RankReduction.Tape FiniteControl
open ModulusScan

def modulusIndex (d:ℕ):=Classical.choose (Search.first_modulus (d+1) (Nat.zero_lt_succ _))
def modulus (d:ℕ):=digits (d+1) (modulusIndex d)
theorem modulus_ok (d:ℕ):Irreducible (divisor (modulus d)):=(Classical.choose_spec (Search.first_modulus (d+1) (Nat.zero_lt_succ _))).2.2.1
theorem modulus_steps:TraceClock.Runs (fun d=>tally (d+1)) (fun d=>RawTape.bits (modulus d))
    (fun d=>2^((d+1)+(d+1)/2)):=by
  obtain ⟨D,o,A,e,work⟩:=Search.original;refine ⟨D,o,A,e,?_⟩;intro d
  obtain ⟨i,_,irr,least,t,paid,done_⟩:=work (d+1) (Nat.zero_lt_succ _)
  have ref:=Classical.choose_spec (Search.first_modulus (d+1) (Nat.zero_lt_succ _))
  have smallest:∀j, j < modulusIndex d → ¬Irreducible (divisor (digits (d+1) j)):=ref.2.2.2
  have eq:i=modulusIndex d:=by
    apply le_antisymm <;>by_contra! lt
    · exact least _ lt (modulus_ok d)
    · exact smallest _ lt irr
  rw [eq] at done_;simpa only [tally,List.length_replicate] using
    (show ∃u≤2^((d+1)+(d+1)/2)*(A*(d+1+1)^e),FileCall.Returns D o (Fields.word (tally (d+1))) (Fields.word (RawTape.bits (modulus d))) u (A*(d+1+1)^e) from ⟨t,paid,done_⟩)

theorem compose {α:Type} {s mid out:α→Word} {small large:α→ℕ}
    (p:TraceClock.Runs s mid small) (q:TraceClock.Runs mid out large) (pos:∀x,0<large x) (le:∀x,small x≤large x)
    (H h:ℕ) (size_:∀x,(mid x).length≤H*((s x).length+1)^h):
    TraceClock.Runs s out large:=by
  obtain ⟨D,o,A,a,first⟩:=p;obtain ⟨M,m,B,b,second⟩:=q
  have poly:PolyBound (fun n=>A*(n+1)^a+1+B*(H*(n+1)^h+1)^b):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,c,total⟩:=poly;refine ⟨call D o M,Preparation.slot o m,C,c,?_⟩;intro x
  let N:=(s x).length;let I:=A*(N+1)^a;let J:=B*((mid x).length+1)^b;let R:=large x
  obtain ⟨t,ct,pre⟩:=first x;obtain ⟨u,cu,post⟩:=second x
  obtain ⟨v,cv,ret⟩:=FileCall.executed D o M m _ _ _ t u I J pre post
  have upper:J≤B*(H*(N+1)^h+1)^b:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (size_ x)) _)
  have budget:I+1+J≤C*(N+1)^c:=(Nat.add_le_add_left upper (I+1)).trans (total N)
  have front:t≤R*I:=ct.trans (Nat.mul_le_mul_right I (le x))
  have back:u≤R*J:=cu
  have sum_:v≤R*(C*(N+1)^c):=calc
    v≤t+1+u:=cv
    _≤R*I+R*1+R*J:=Nat.add_le_add (Nat.add_le_add front (Nat.le_mul_of_pos_left _ (pos x))) back
    _=R*(I+1+J):=by ring
    _≤R*(C*(N+1)^c):=Nat.mul_le_mul_left _ budget
  exact ⟨v,sum_,space_mono ret (show max I J≤C*(N+1)^c by omega)⟩

def p {w:ℕ} (C:CircuitEncoding.Circuit (Fin w)) (d:ℕ):Voting.Problem:=⟨d,w,C,modulus d⟩
theorem from_source {α:Type} (s:α→Word) (w d:α→ℕ) (C:∀x,CircuitEncoding.Circuit (Fin (w x)))
    (code:Prints s (fun x=>ExplicitFile.word (C x))) (width:Prints s (fun x=>tally (w x)))
    (degree:Prints s (fun x=>tally (d x+1))):
    TraceClock.Runs s (fun x=>Voting.answer (p (C x) (d x))) (fun x=>(2^(d x+1))^2):=by
  let k:=fun x=>d x+1;let selected:=fun x=>p (C x) (d x);let bits:=fun x=>RawTape.bits (modulus (d x))
  have prep:TraceClock.Runs (fun x=>tally (k x)) bits (fun x=>2^(k x+k x/2)):=by
    obtain ⟨D,o,A,e,run_⟩:=modulus_steps;exact ⟨D,o,A,e,fun x=>run_ (d x)⟩
  let saved:=fun x=>Files.pair (bits x) (s x)
  have mod_:Prints saved bits:=fst_ bits s
  have src:=snd_ bits s
  have printed:Prints saved (fun x=>Voting.header (selected x)):=(src.then_ code).both ((src.then_ width).both mod_)
  obtain ⟨H,h,deg⟩:=degree.size_bound
  have narrow (x:α):(bits x).length≤H*((s x).length+1)^h:=by
    change (RawTape.bits (modulus (d x))).length≤_;rw [RawTape.bits_length];simpa only [tally,List.length_replicate] using deg x
  have construct:=TraceClock.around (fun x=>by positivity) degree prep printed H h narrow
  obtain ⟨D,o,A,e,all_⟩:=Voting.count_file
  have scan:TraceClock.Runs (fun x=>Voting.header (selected x)) (fun x=>Voting.answer (selected x)) (fun x=>(2^k x)^2):=by
    refine ⟨D,o,A,e,?_⟩;intro x;simpa only [sq] using all_ (selected x)
  obtain ⟨F,f,hc⟩:=code.size_bound;obtain ⟨G,g,hw⟩:=width.size_bound
  have total:PolyBound (fun n=>2*(F*(n+1)^f)+(2*(G*(n+1)^g)+H*(n+1)^h+1)+1):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A0,a,limit⟩:=total
  apply compose construct scan (fun _=>by positivity) (fun x=>by
    rw [←pow_mul];exact Nat.pow_le_pow_right (by decide) (by omega)) A0 a
  intro x;apply le_trans _ (limit (s x).length)
  change (Files.pair (ExplicitFile.word (C x)) (Files.pair (tally (w x)) (bits x))).length≤_
  rw [NativeDfsLeaf.Product.pair_size,NativeDfsLeaf.Product.pair_size]
  have c:=hc x;have w_:=hw x;have b_:=narrow x;dsimp only;omega

end Paper7.NormalBarrier.BinaryModulus.Physical.Original
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.Original.from_source

