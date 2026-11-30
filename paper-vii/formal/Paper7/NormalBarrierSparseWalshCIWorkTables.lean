import Paper7.NormalBarrierSparseWalshCIWork
import Paper7.NormalBarrierSparseWalshCIAcquire

/-! Charge lookup, complete table construction and every visited
butterfly and transform node. Both children of every transform are
computed once and shared by the butterfly output halves. -/
namespace Paper7.NormalBarrier.SparseWalshCI.Work
open QuadraticVerifier QuotientRecovery FastWalsh

def lookup : Table α n→X n→Job α
  | .leaf v,_=>(v,1)
  | .node u v,i=>
    let r:=lookup (if i 0=0 then u else v) (i ∘ Fin.succ);(r.1,r.2+1)

theorem lookup_exact (T : Table α n) (i : X n) : lookup T i=(get T i,n+1) := by
  induction T with
  | leaf=>rfl
  | node u v l r=>by_cases e:i 0=0 <;> simp [lookup,FastWalsh.get,e,l,r]

def build : (n : ℕ)→(X n→Job α)→Job (Table α n)
  | 0,f=>let r:=f 0;(.leaf r.1,r.2+1)
  | n+1,f=>
    let l:=build n (fun i=>f (Fin.cons 0 i))
    let r:=build n (fun i=>f (Fin.cons 1 i))
    (.node l.1 r.1,l.2+r.2+1)

theorem build_returns (f : X n→Job α) : (build n f).1=(tabulate n (fun i=>(f i).1)).1 := by
  induction n with | zero=>rfl | succ n ih=>simp only [build,tabulate,ih]

theorem build_exact (f : X n→Job α) (C : ℕ) (cap : ∀i,(f i).2≤C) :
    (build n f).1=(tabulate n (fun i=>(f i).1)).1 ∧ (build n f).2+1≤2^n*(C+2) := by
  induction n with
  | zero=>exact ⟨rfl,by simp only [build,pow_zero,one_mul];have h:=cap 0;omega⟩
  | succ n ih=>
    obtain ⟨lv,lc⟩:=ih (fun i=>f (Fin.cons 0 i)) (fun i=>cap _)
    obtain ⟨rv,rc⟩:=ih (fun i=>f (Fin.cons 1 i)) (fun i=>cap _)
    simp only [build,tabulate,lv,rv,pow_succ,true_and]
    nlinarith only [lc,rc]

def forkPrice : ℕ→ℕ
  | 0=>5
  | n+1=>2*forkPrice n+3

def fftPrice : ℕ→ℕ
  | 0=>1
  | n+1=>2*fftPrice n+forkPrice n+3

theorem fork_cost (n : ℕ) : forkPrice n+3=8*2^n := by
  induction n with | zero=>rfl | succ n ih=>rw [forkPrice,pow_succ];omega

theorem fft_cost (n : ℕ) : fftPrice n=(4*n+1)*2^n := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [fftPrice,ih,pow_succ];have f:=fork_cost n;nlinarith only [f]

def forkJob : Table ℤ n→Table ℤ n→(Table ℤ n×Table ℤ n)×ℕ
  | .leaf a,.leaf b=>((.leaf (a+b),.leaf (a-b)),5)
  | .node a b,.node c d=>
    let l:=forkJob a c
    let r:=forkJob b d
    ((.node l.1.1 r.1.1,.node l.1.2 r.1.2),l.2+r.2+3)

theorem fork_value (a b : Table ℤ n) :
    (forkJob a b).1.1=(butterfly a b).1 ∧ (forkJob a b).1.2=(butterfly a b).2.1 ∧
    (forkJob a b).2=forkPrice n := by
  induction a with
  | leaf u=>cases b;exact ⟨rfl,rfl,rfl⟩
  | @node n l r li ri=>
    cases b with | node u v=>
      obtain ⟨l1,l2,lw⟩:=li u
      obtain ⟨r1,r2,rw_⟩:=ri v
      simp only [forkJob,butterfly,l1,r1,l2,r2,lw,rw_,forkPrice,true_and];omega

def fftJob : Table ℤ n→Job (Table ℤ n)
  | .leaf a=>(.leaf a,1)
  | .node lo hi=>
    let l:=fftJob lo
    let r:=fftJob hi
    let p:=forkJob l.1 r.1
    (.node p.1.1 p.1.2,l.2+r.2+p.2+3)

theorem fft_value (v : Table ℤ n) : fftJob v=((transform v).1,fftPrice n) := by
  induction v with
  | leaf=>rfl
  | @node n u v l r=>
    obtain ⟨a,b,c⟩:=fork_value (transform u).1 (transform v).1
    simp only [fftJob,l,r,transform,a,b,c,fftPrice];congr 1;omega

end Paper7.NormalBarrier.SparseWalshCI.Work
#print axioms Paper7.NormalBarrier.SparseWalshCI.Work.fft_value
#print axioms Paper7.NormalBarrier.SparseWalshCI.Work.fft_cost
