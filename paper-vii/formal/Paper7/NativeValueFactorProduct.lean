import Paper7.NativeValueFactorBank

/-! The ordinary decision suffix multiplies the actual returned list of
mixed-ring factors. Its true input length pays for the projected bank,
all its rows, real arithmetic and the empty product. -/
noncomputable section
namespace Paper7.NativeValueOracle.Factors
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLeaf.RingFiles NativeBinary
open CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages PermissionModulusSchedule
open scoped BigOperators

def Bank.at_ (z:Bank) (j:ℕ):Element z.s z.w z.ell:=if h:j<z.N then z.factor ⟨j,h⟩ else 0
def Bank.job (z:Bank):Product.Job:=⟨z.file,z.s,z.w,z.ell,z.N,1⟩
def Bank.shape (z:Bank):Bare.Problem:=⟨[],z.s,z.w,z.ell,z.N,0⟩
def Bank.staged (z:Bank):Files.Word:=Files.pair z.shape.source z.data
def Bank.answer (z:Bank):Files.Word:=block z.s z.w z.ell (∏i,z.factor i)

theorem start:Prints Bank.staged (fun z=>z.job.start):=by
  have p:=copy Bank.staged
  have a:Prints Bank.staged (fun z=>z.shape.source):=p.first
  have one:Prints Bank.staged (fun z=>block z.s z.w z.ell 1):=a.then_ ((Bare.neutral true).reindex Bank.shape)
  have ctx:Prints Bank.staged Bank.file:=(one.length_.congr (fun _=>congrArg tally (width ..))).both p.second
  have hdr:=a.then_ ((emits_header Bare.Problem.source (by decide:5≤252) (fun z=>Bare.fields z 2) (Bare.measured 2) 5 le_rfl).reindex Bank.shape)
  exact (ctx.both hdr).both ((constant Bank.staged []).both (a.second.second.second.second.first.both one))

theorem product_file:Computes Bank.staged Bank.answer:=by
  obtain ⟨D,o,A,e,rows⟩:=reader.computes
  obtain ⟨M,m,C,d,run_⟩:=Product.any D o
  let T:=fun n=>A*(3*n+2)^e
  let P:=fun n=>C*(n+2)^d
  have fee:PolyBound (fun n=>(n+1)*(P n+28*T n)+P n+16*T n):=by
    dsimp only [T,P];repeat' first|exact PolyBound.identity|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow|apply PolyBound.constant
  obtain ⟨K,h,pay⟩:=fee
  apply start.computes.then_
  refine ⟨M,m,K,h,?_⟩;intro z
  let n:=z.job.start.length
  have extent:z.file.length+(head z.s z.w z.ell).length+z.N+z.B+1≤n:=by
    dsimp only [n,Product.Job.start,Bank.job,Product.state];simp only [Product.pair_size,tally,List.length_replicate,RingFiles.width,Bank.B];omega
  have N:z.N≤n:=by omega
  have reader_ (j:ℕ) (hj:j<z.N):∃u≤T n,FileCall.Returns D o (Fields.word (Files.pair z.file (tally j)))
      (Fields.word (block z.s z.w z.ell (z.at_ j))) u (T n):=by
    let idx:Fin z.N:=⟨j,hj⟩
    obtain ⟨u,hu,ok⟩:=rows ⟨z,idx⟩
    have len:(At.source ⟨z,idx⟩).length+1≤3*n+2:=by
      simp only [At.source,Product.pair_size,tally,List.length_replicate];change 2*z.file.length+j+1+1≤_;omega
    have cap:=Nat.mul_le_mul_left A (Nat.pow_le_pow_left len e)
    rw [Bank.at_,dif_pos hj]
    exact ⟨u,hu.trans cap,space_mono ok cap⟩
  obtain ⟨u,hu,done_⟩:=run_ z.job z.at_ (T n) (T n) reader_
  let p:=C*(Product.scale z.file z.s z.w z.ell z.N+1)^d
  have prop:p≤P n:=Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by exact Nat.le_trans (Nat.add_le_add_right extent 1) (by omega)) d)
  have ans:Product.total (1:Element z.s z.w z.ell) z.at_ z.N=∏i,z.factor i:=by
    rw [Product.total_eq,one_mul,←Fin.prod_univ_eq_prod_range];apply Finset.prod_congr rfl;intro i _;exact dif_pos i.isLt
  change u≤(z.N+1)*(p+28*T n) at hu
  change FileCall.Returns M m (Fields.word z.job.start) (Fields.word (block z.s z.w z.ell (Product.total 1 z.at_ z.N))) u (p+16*T n) at done_
  rw [ans] at done_
  have bound: u≤(n+1)*(P n+28*T n):=hu.trans (Nat.mul_le_mul (Nat.add_le_add_right N 1) (Nat.add_le_add_right prop _))
  have all_:(n+1)*(P n+28*T n)+P n+16*T n≤K*(n+1)^h:=pay n;refine ⟨u,?_,space_mono done_ ?_⟩ <;>change _≤K*(n+1)^h <;>omega

end Paper7.NativeValueOracle.Factors
#print axioms Paper7.NativeValueOracle.Factors.product_file
