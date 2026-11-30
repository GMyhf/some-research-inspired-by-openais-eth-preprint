import Paper7.NativeDfsPolynomialFiles
import Paper7.NativeDfsMeasuredIteration

/-! File programs whose time may include an explicit multiplicative
search factor, with a separate polynomial bound at every physical clock.
The controller starts each iteration at the same scratch origin. -/
noncomputable section
namespace Paper7.NormalBarrier.TraceClock
open NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def Runs {α:Type} (src out:α→Word) (factor:α→ℕ):Prop:=
  ∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀x,let P:=A*((src x).length+1)^e
    ∃t≤factor x*P,FileCall.Returns D o (Fields.word (src x)) (Fields.word (out x)) t P
theorem ordinary {α:Type} {s b:α→Word} (p:Prints s b):Runs s b (fun _=>1):=by
  obtain ⟨D,o,A,e,go⟩:=p.computes;exact ⟨D,o,A,e,fun x=>by simpa only [Nat.one_mul] using go x⟩

theorem around {α:Type} {a ask ans out:α→Word} {f:α→ℕ} (pos:∀x,0<f x)
    (req:Prints a ask) (solve:Runs ask ans f) (post:Prints (fun x=>pair (ans x) (a x)) out)
    (H h:ℕ) (small:∀x,(ans x).length≤H*((a x).length+1)^h):Runs a out f:=by
  obtain ⟨Q,q,A,e,body⟩:=solve
  obtain ⟨B,b,sz⟩:=req.size_bound
  obtain ⟨D,o,C,c,go⟩:=callback req post Q q
  let inner:=fun n=>A*(B*(n+1)^b+1)^e
  let extra:=fun n=>C*(n+H*(n+1)^h+1)^c
  have pay:PolyBound (fun n=>extra n+inner n):=by
    dsimp only [inner,extra];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨F,d,bill⟩:=pay;refine ⟨D,o,F,d,?_⟩;intro x
  let n:=(a x).length;let I:=A*((ask x).length+1)^e;let R:=C*(n+(ans x).length+1)^c
  obtain ⟨t,ct,run_⟩:=body x
  obtain ⟨u,cu,done_⟩:=go x t I run_
  have i:I ≤ inner n:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (sz x)) _)
  have r:R≤extra n:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.add_le_add_left (small x) n)) _)
  have total:R+I≤F*(n+1)^d:=(Nat.add_le_add r i).trans (bill n)
  have charged:u≤f x*(F*(n+1)^d):=calc
    u≤R+t:=cu
    _≤f x*R+f x*I:=Nat.add_le_add (Nat.le_mul_of_pos_left _ (pos x)) ct
    _≤f x*(F*(n+1)^d):=by rw [←Nat.mul_add];exact Nat.mul_le_mul_left _ total
  exact ⟨u,charged,space_mono done_ total⟩

def from_ {α:Type} (n:α→ℕ) (s:α→ℕ→Word) (p:Σx,Fin (n x)):Word:=false::s p.1 p.2.val
def into {α:Type} (n:α→ℕ) (s:α→ℕ→Word) (p:Σx,Fin (n x)):Word:=decide (p.2.val+1=n p.1)::s p.1 (p.2.val+1)
theorem repeated {α:Type} (source out:α→Word) (n f:α→ℕ) (s:α→ℕ→Word)
    (alive:∀x,0<n x) (factor_:∀x,0<f x) (B b:ℕ)
    (size_:∀x j,j≤n x→(s x j).length≤B*((source x).length+1)^b)
    (init:Prints source (fun x=>s x 0)) (final_:Prints (fun x=>s x (n x)) out)
    (kernel:Runs (from_ n s) (into n s) (fun p=>f p.1)):
    Runs source out (fun x=>n x*f x):=by
  obtain ⟨D,o,A,e,body⟩:=kernel
  obtain ⟨M,m,C,c,iterate⟩:=Exchange.Controller.bounded D o
  obtain ⟨Z,z,G,g,outer⟩:=callback init ((fst_ (fun x=>s x (n x)) source).then_ final_) M m
  let L:=fun N=>B*(N+1)^b;let P:=fun N=>A*(L N+2)^e
  let V:=fun N=>C*(L N+1)^c;let F:=fun N=>116*(L N+1);let H:=fun N=>G*(N+L N+1)^g
  have poly:PolyBound (fun N=>H N+V N+F N+28*P N):=by
    dsimp only [L,P,V,F,H];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨K,k,cap⟩:=poly;refine ⟨Z,z,K,k,?_⟩;intro x
  let N:=(source x).length;let R:=n x;let Q:=f x;let S:=P N
  have step_ (j:ℕ) (live:j<R):∃t≤Q*S,FileCall.Returns D o (Fields.word (false::s x j))
      (Fields.word (decide (j+1=R)::s x (j+1))) t S:=by
    let v:(Σx,Fin (n x)):=⟨x,⟨j,live⟩⟩
    obtain ⟨t,ct,d⟩:=body v
    have size:(from_ n s v).length+1≤L N+2:=by change (false::s x j).length+1≤_;rw [List.length_cons];exact Nat.add_le_add_right (Nat.succ_le_succ (size_ x j live.le)) 1
    have cost:A*((from_ n s v).length+1)^e≤S:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size _)
    exact ⟨t,ct.trans (Nat.mul_le_mul_left Q cost),space_mono d cost⟩
  obtain ⟨t,ct,mid⟩:=iterate R (s x) (L N) (Q*S) S (alive x) (size_ x) step_
  obtain ⟨u,cu,done_⟩:=outer x t (V N+16*S) mid
  let Hx:=G*(N+(s x (n x)).length+1)^g
  have overhead:Hx≤H N:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (by have z:=size_ x (n x) le_rfl;change (s x (n x)).length≤L N at z;omega) _)
  have cost_:H N+V N+F N+28*S≤K*(N+1)^k:=cap N
  have large:0<R*Q:=Nat.mul_pos (alive x) (factor_ x)
  have cover:H N+V N≤R*Q*(H N+V N):=Nat.le_mul_of_pos_left _ large
  have bill:u≤R*Q*(K*(N+1)^k):=calc
    u≤Hx+t:=cu
    _≤H N+(V N+R*(F N+28*(Q*S))):=Nat.add_le_add overhead ct
    _=H N+V N+R*(F N+28*(Q*S)):=by ring
    _≤R*Q*(H N+V N)+R*(Q*F N+28*(Q*S)):=Nat.add_le_add cover
      (Nat.mul_le_mul_left R (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (factor_ x)) _))
    _=R*Q*(H N+V N+F N+28*P N):=by dsimp only [S];ring
    _≤R*Q*(K*(N+1)^k):=Nat.mul_le_mul_left _ cost_
  exact ⟨u,bill,space_mono done_ (show Hx+(V N+16*S)≤K*(N+1)^k by omega)⟩
end Paper7.NormalBarrier.TraceClock
#print axioms Paper7.NormalBarrier.TraceClock.around
#print axioms Paper7.NormalBarrier.TraceClock.repeated

