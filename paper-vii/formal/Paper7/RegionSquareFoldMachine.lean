import Paper7.NativeDfsFileForward
import Paper7.RegionSquareFoldStep
/-! The same standard machine runs each completed subcall and actual
word update, summing their elapsed times with independent peak head bounds. -/
noncomputable section
namespace Paper7.RegionHierarchy.Square.Fold
open NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped BigOperators

theorem machine (p:Bool) (D:Decider) (d:Fin D.k):
    ∃Z:Decider,∃o:Fin Z.k,∃A e:ℕ,∀(x:Source) (F:ℝ) (W:ℕ),0<x.n→0<x.w→0≤F→
    (∀j<x.n,∃t:ℕ,(t:ℝ)≤F ∧ FileCall.Returns D d (Fields.word (x.request j)) (Fields.word (x.reply j)) t W)→
    let P:=A*(x.file.length+1)^e
    ∃t:ℕ,(t:ℝ)≤(P:ℝ)*(1+F) ∧ FileCall.Returns Z o (Fields.word x.file)
      (Fields.word (Arithmetic.bits x.w (x.acc p x.n))) t (P+16*W):=by
  obtain ⟨C,c,B,b,combine⟩:=callback (requested p) (result_file p) D d
  obtain ⟨L,l,G,g,walk⟩:=Deployment.measured_iteration C c
  obtain ⟨Z,o,H,h,boot⟩:=forward (start_file p) L l
  let span:=fun N:ℕ=>6*(N+1)
  let local_:=fun N:ℕ=>B*(span N+N+2)^b
  let loop:=fun N:ℕ=>G*(span N+1)^g
  let front:=fun N:ℕ=>H*(N+1)^h
  let cap:=fun N:ℕ=>front N+1+loop N+16*(local_ N)+N*(116*(span N+1)+28*local_ N+28)
  have poly:PolyBound cap:=by
    dsimp only [cap,front,loop,span,local_]
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=poly;refine ⟨Z,o,A,e,?_⟩
  intro x F W pos width nonneg actual
  let N:=x.file.length;let P:=A*(N+1)^e;let M:=span N;let R:=local_ N;let T:=loop N;let S:=front N
  have input_:N=2*x.n+(2*x.w+x.origin.length+1)+1:=by
    simp only [N,Source.file,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate]
  have nN:x.n≤N:=by omega
  have wN:x.w≤N:=by omega
  have states (j:ℕ) (_:j≤x.n):(x.state p j).length≤M:=by
    unfold Source.state;split
    next h=>exact bounds x p j h
    next _=>rw [Arithmetic.length_bits];dsimp only [M,span];omega
  have rounds (j:ℕ) (live:j<x.n):∃u:ℕ,(u:ℝ)≤(R:ℝ)+F ∧ FileCall.Returns C c
      (Fields.word (false::x.state p j)) (Fields.word (decide (j+1=x.n)::x.state p (j+1))) u (R+W):=by
    let z:Visit:=⟨x,j,live⟩
    obtain ⟨s,hs,go⟩:=actual j live
    obtain ⟨u,hu,ret⟩:=combine z s W go
    have si: (z.input p).length≤M+1:=Nat.add_le_add_right (bounds x p j live) 1
    have ans:z.answer.length=x.w:=Arithmetic.length_bits ..
    let J:=B*((z.input p).length+z.answer.length+1)^b
    have small:J≤R:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [M] at si;omega) _)
    have clock:(u:ℝ)≤(J:ℝ)+(s:ℝ):=by exact_mod_cast hu
    change FileCall.Returns C c (Fields.word (false::x.step p j)) _ u (J+W) at ret
    rw [Source.state,if_pos live]
    exact ⟨u,clock.trans (add_le_add (Nat.cast_le.mpr small) hs),space_mono ret (Nat.add_le_add_right small _)⟩
  obtain ⟨t,time_,run⟩:=walk x.n (x.state p) M (R+W) (fun _=>(R:ℝ)+F) pos states rounds
  rw [Source.state,if_pos pos,Source.state,if_neg (Nat.lt_irrefl _)] at run
  obtain ⟨u,hu,ret⟩:=boot (⟨x,width⟩:Wide) _ t (T+16*(R+W)) run
  have clock:(u:ℝ)≤((S+1:ℕ):ℝ)+(t:ℝ):=by exact_mod_cast hu
  have prices:(t:ℝ)≤(T:ℝ)+(x.n:ℝ)*(((116*(M+1):ℕ):ℝ)+28*((R:ℝ)+F)):=by
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using time_
  let fixed:=S+1+T+x.n*(116*(M+1)+28*R)
  have cap_:S+1+T+16*R+N*(116*(M+1)+28*R+28)≤P:=pay N
  have repeated:=Nat.mul_le_mul_right (116*(M+1)+28*R+28) nN
  have room:fixed+28*x.n≤P:=by
    calc fixed+28*x.n=S+1+T+x.n*(116*(M+1)+28*R+28):=by dsimp only [fixed];ring
         _≤S+1+T+N*(116*(M+1)+28*R+28):=Nat.add_le_add_left repeated _
         _≤P:=by omega
  have f:((fixed:ℕ):ℝ)≤(P:ℝ):=Nat.cast_le.mpr (Nat.le_of_add_right_le room)
  have linear:((28*x.n:ℕ):ℝ)*F≤(P:ℝ)*F:=mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) nonneg
  have paid:(u:ℝ)≤(fixed:ℝ)+((28*x.n:ℕ):ℝ)*F:=by
    unfold fixed;push_cast at clock prices ⊢;nlinarith only [clock,prices]
  refine ⟨u,paid.trans (by rw [mul_add,mul_one];exact add_le_add f linear),space_mono ret ?_⟩
  change max S (T+16*(R+W))≤P+16*W
  rw [Nat.mul_add];omega

end Paper7.RegionHierarchy.Square.Fold
#print axioms Paper7.RegionHierarchy.Square.Fold.machine
