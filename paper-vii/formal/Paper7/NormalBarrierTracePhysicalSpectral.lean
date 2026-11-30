import Paper7.NormalBarrierTracePhysicalSparseSemantics
import Paper7.NormalBarrierTracePhysicalBare
/-! The full sparse-spectrum counting machine starts on the naked circuit
and a binary bound. Parsing the bound is charged once, before the q² hits. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical.Spectral
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.MaskFile
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages CircuitEncoding FiniteControl
def N (x:Job):=x.w+(Code.write x.C).length
def L (x:Job):=N x+digits x.s
def source (a:Job):=Files.pair (Code.write a.C) (bits a.s)

theorem compact_size (a:Job):(compact a).length≤4*(N a+1):=by
  simp only [compact,code,ExplicitFile.word,NativeDfsLeaf.Product.pair_size,List.length_append,ResidueSegments.unary_length,tally,List.length_replicate,N]
  have c:cap a.s a.w≤a.w+1:=min_le_right ..;omega
theorem original:∃M:Decider,∃o:Fin M.k,∃A e:ℕ,∀x:Job,
    ∃t≤(x.s+1)^2*(A*(N x+1)^e),
      FileCall.Returns M o (Fields.word (source x)) (Fields.word (answer x)) t (A*(L x+1)^e):=by
  obtain ⟨D,o,B,b,go⟩:=Bare.solve Job.w Job.C (fun x=>bits x.s) compact (fun _=>1)
    (fun _=>Nat.zero_lt_one) (TraceClock.ordinary header)
  obtain ⟨E,e,J,j,count⟩:=scanner
  obtain ⟨K,klog⟩:=digits_fee b
  let base:=fun n=>J*(4*(n+1)+1)^j
  let full:=fun n=>B*(n+1)^b*K+1+64*(n+1)^2*base n
  have poly:PolyBound (fun n=>full n+B*(n+1)^b+base n):=by
    dsimp only [full,base];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,a,pay⟩:=poly;refine ⟨call D o E,Preparation.slot o e,A,a,?_⟩;intro x
  let n:=N x;let z:=digits x.s;let V:=x.s+1;let P:=B*(L x+1)^b
  let Q:=J*((compact x).length+1)^j
  obtain ⟨t,ht,first⟩:=go x
  have length_:(bits x.s).length=z:=SparseBudget.marks x.s
  rw [length_,one_mul] at ht
  rw [length_] at first
  obtain ⟨u,hu,second⟩:=count x
  obtain ⟨v,cv,done_⟩:=FileCall.executed D o E e _ _ _ t u P Q first second
  have logs:(L x+1)^b≤(n+1)^b*(z+1)^b:=by
    rw [←Nat.mul_pow];apply Nat.pow_le_pow_left
    change n+z+1≤(n+1)*(z+1);nlinarith [Nat.zero_le (n*z)]
  have cp:P≤V*(B*(n+1)^b*K):=calc
    _≤B*((n+1)^b*(z+1)^b):=Nat.mul_le_mul_left B logs
    _≤B*((n+1)^b*(K*V)):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (klog x.s))
    _=_:=by ring
  have cap:Q≤base n:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (compact_size x)) _)
  have ww:x.w+1≤n+1:=by dsimp only [n,N];omega
  have q:2^degree x≤8*(n+1)*V:=(width_bound x.s x.w).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ww))
  have back:u≤V^2*(64*(n+1)^2*base n):=calc
    _≤(2^degree x)^2*Q:=hu
    _≤(8*(n+1)*V)^2*base n:=Nat.mul_le_mul (Nat.pow_le_pow_left q _) cap
    _=_:=by ring
  have pos:0<V:=Nat.zero_lt_succ _
  have v2:V≤V^2:=by rw [sq];exact Nat.le_mul_of_pos_right _ pos
  have chosen:full n≤A*(n+1)^a:=(Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans (pay n))
  have charge:v≤V^2*(A*(n+1)^a):=calc
    v≤t+1+u:=cv
    _≤V^2*(B*(n+1)^b*K)+V^2*1+V^2*(64*(n+1)^2*base n):=Nat.add_le_add
      (Nat.add_le_add (ht.trans (cp.trans (Nat.mul_le_mul_right _ v2))) (Nat.le_mul_of_pos_left _ (pow_pos pos 2))) back
    _=V^2*full n:=by dsimp only [full];ring
    _≤V^2*(A*(n+1)^a):=Nat.mul_le_mul_left _ chosen
  have size_:n≤L x:=Nat.le_add_right .. 
  have space_:Q≤base (L x):=cap.trans (Nat.mul_le_mul_left J (Nat.pow_le_pow_left
    (Nat.succ_le_succ (Nat.mul_le_mul_left 4 (Nat.succ_le_succ size_))) j))
  have stored:max P Q≤A*(L x+1)^a:=by
    have h:=pay (L x);change full (L x)+P+base (L x)≤_ at h;omega
  exact ⟨v,charge,space_mono done_ stored⟩
end Paper7.NormalBarrier.BinaryModulus.Physical.Spectral
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.Spectral.original

