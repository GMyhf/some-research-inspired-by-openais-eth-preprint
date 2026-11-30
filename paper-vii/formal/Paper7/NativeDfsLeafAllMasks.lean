import Paper7.NativeDfsLeafMaskStep
import Paper7.NativeDfsLeafEmptyProduct
/-! A single true ordinary machine for the complete leaf sum. Its
only subroutine contract is the original local evaluator on individual
vertex entries. No products, intermediate sums or execution traces
are loaded. Visiting every binary mask costs time but no extra space. -/
noncomputable section
namespace Paper7.NativeDfsLeaf.MaskSum
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.RingFiles
open CircuitLanguages CircuitLanguages.Preparation FiniteControl ReductionLanguages
open scoped BigOperators

def scale (ctx:List Bool) (s w ell N E:ℕ):ℕ:=Product.scale ctx s w ell N+E

theorem bound_state (ctx:List Bool) (s w ell N E h:ℕ) (x:Element s w ell):
    (state ctx s w ell N (MaskFile.mask E h) x).length≤10*(scale ctx s w ell N E+1):=by
  simp only [state,fixed,Product.pair_size,tally,List.length_replicate,MaskFile.size,RingFiles.width,scale,Product.scale];omega

theorem bound_vertex (ctx:List Bool) (s w ell N E h:ℕ):
    Product.scale (pair ctx (MaskFile.mask E h)) s w ell N+1≤3*(scale ctx s w ell N E+1):=by
  simp only [scale,Product.scale,Product.pair_size,MaskFile.size];omega

theorem ordinary (D:Decider) (d:Fin D.k):∃Z:Decider,∃o:Fin Z.k,∃C e:ℕ,
    ∀(ctx:List Bool) (s w ell N E:ℕ) (value:ℕ→ℕ→Element s w ell) (T W:ℕ),
    (∀h<2^E,∀j<N,∃u≤T,FileCall.Returns D d (Fields.word (pair (pair ctx (MaskFile.mask E h)) (tally j)))
      (Fields.word (block s w ell (value h j))) u W)→
    let P:=C*(scale ctx s w ell N E+1)^e
    let sum_:=∑h∈Finset.range (2^E),Product.total 1 (value h) N
    ∃u≤(2^E+1)*(P+784*(N+1)*T),FileCall.Returns Z o
      (Fields.word (state ctx s w ell N (MaskFile.mask E 0) 0)) (Fields.word (block s w ell sum_)) u (P+256*W):=by
  obtain ⟨J,q,A,a,vertex⟩:=Product.any D d
  obtain ⟨B,r,H,b,step_⟩:=Sample.ordinary J q
  obtain ⟨Z,o,K,k,iterate⟩:=Exchange.Controller.bounded B r
  have poly_:PolyBound (fun n=>K*(10*(n+1)+1)^k+116*(10*(n+1)+1)+44*(H*(13*(n+1))^b)+
      44*(n+1)*(A*(3*(n+1))^a)):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,poly⟩:=poly_;refine ⟨Z,o,C,e,?_⟩;intro ctx s w ell N E value T W entries
  let n:=scale ctx s w ell N E;let L:=10*(n+1);let P:=A*(3*(n+1))^a;let U:=H*(13*(n+1))^b;let Q:=K*(L+1)^k;let cap:=C*(n+1)^e
  let num:=2^E;let term:=fun h=>Product.total 1 (value h) N
  let V:=fun h=>∑i∈Finset.range h,term i
  let fs:=fun h=>if h=num then block s w ell (V h) else state ctx s w ell N (MaskFile.mask E h) (V h)
  have vertices:N≤n:=by unfold n scale Product.scale;omega
  have word:ell*PermissionModulusSchedule.degree s*w≤n:=by unfold n scale Product.scale;omega
  have len (h:ℕ) (_:h≤num):(fs h).length≤L:=by
    dsimp only [fs];split
    · rw [RingFiles.width];unfold L;omega
    · exact bound_state .. 
  let ts:=U+(N+1)*(P+28*T);let ws:=U+P+16*W
  have local_ (h:ℕ) (hh:h<num):∃t≤ts,FileCall.Returns B r (Fields.word (false::fs h))
      (Fields.word (decide (h+1=num)::fs (h+1))) t ws:=by
    let j:Product.Job:=⟨pair ctx (MaskFile.mask E h),s,w,ell,N,1⟩
    let z:Sample:=⟨s,w,ell,N,⟨E,h,hh⟩,ctx,V h,term h⟩
    obtain ⟨u,hu,pr⟩:=vertex j (value h) T W (entries h hh)
    have pc:A*(Product.scale (pair ctx (MaskFile.mask E h)) s w ell N+1)^a≤P:=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (bound_vertex ..) _)
    change u≤(N+1)*(A*(Product.scale (pair ctx (MaskFile.mask E h)) s w ell N+1)^a+28*T) at hu
    have used:FileCall.Returns J q (Fields.word z.request) (Fields.word z.response) u (P+16*W):=
      space_mono pr (Nat.add_le_add_right pc _)
    have time_:u≤(N+1)*(P+28*T):=hu.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right pc _))
    obtain ⟨t,ht,move⟩:=step_ z u (P+16*W) used
    have before_:z.start=false::fs h:=by simp only [Sample.start,z,fs,if_neg (Nat.ne_of_lt hh)]
    have next_:V (h+1)=V h+term h:=Finset.sum_range_succ ..
    have after_:z.result=decide (h+1=num)::fs (h+1):=by
      by_cases done_:h+1=num
      · simp only [Sample.result,z,fs,done_,if_true,decide_true]
        rw [if_pos (show num=2^E from rfl)]
        rw [←done_,next_]
      · have no:h+1≠2^E:=done_
        simp only [Sample.result,z,no,if_false,fs,done_,decide_false,next_]
    have count:z.start.length+z.response.length+1≤13*(n+1):=by
      rw [before_,List.length_cons];change _+(block s w ell (term h)).length+1≤_;rw [RingFiles.width]
      have small:=len h (by omega);change (fs h).length≤10*(n+1) at small;omega
    have rate:H*(z.start.length+z.response.length+1)^b≤U:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left count _)
    have paid:=space_mono move (Nat.add_le_add_right rate (P+16*W))
    rw [before_,after_] at paid
    exact ⟨t,by change t≤U+(N+1)*(P+28*T);omega,space_mono paid (by change U+(P+16*W)≤U+P+16*W;omega)⟩
  have pos:0<num:=Nat.two_pow_pos E
  obtain ⟨u,hu,run_⟩:=iterate num fs L ts ws pos len local_
  have start_:fs 0=state ctx s w ell N (MaskFile.mask E 0) 0:=by simp [fs,V,Nat.ne_of_lt pos]
  have final_:fs num=block s w ell (V num):=if_pos rfl
  rw [start_,final_] at run_
  have cap_:Q+116*(L+1)+44*U+44*(n+1)*P≤cap:=poly n
  have first_:P≤(n+1)*P:=Nat.le_mul_of_pos_left P (Nat.zero_lt_succ _)
  have mid_:(N+1)*P≤(n+1)*P:=Nat.mul_le_mul_right _ (Nat.add_le_add_right vertices 1)
  have lower:16*P≤44*(n+1)*P:=by rw [Nat.mul_assoc];omega
  have max_:Q+16*ws≤cap+256*W:=by unfold ws;omega
  have z_:116*(L+1)+28*ts≤cap+784*(N+1)*T:=by
    have shape:116*(L+1)+28*ts=116*(L+1)+28*U+28*((N+1)*P)+784*(N+1)*T:=by unfold ts;ring
    rw [shape];rw [Nat.mul_assoc 44 (n+1) P] at cap_;omega
  change ∃u≤(num+1)*(cap+784*(N+1)*T),FileCall.Returns Z o _ _ u (cap+256*W)
  refine ⟨u,?_,space_mono run_ max_⟩
  calc u≤Q+num*(116*(L+1)+28*ts):=hu
       _≤cap+num*(cap+784*(N+1)*T):=Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ z_)
       _≤(num+1)*(cap+784*(N+1)*T):=by rw [Nat.add_mul num 1,Nat.one_mul,Nat.add_comm cap (num*(cap+784*(N+1)*T))];exact Nat.add_le_add_left (Nat.le_add_right ..) _
end Paper7.NativeDfsLeaf.MaskSum
#print axioms Paper7.NativeDfsLeaf.MaskSum.ordinary
