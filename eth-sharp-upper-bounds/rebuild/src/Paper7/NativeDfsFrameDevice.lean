import Paper7.NativeDfsFrameOperations
/-! One ordinary routine executes every concrete active-frame
instruction and the physical return path. Only a node entry may
call the non-polynomial leaf evaluator; its actual time and space
remain additive in this single transition. -/
noncomputable section
namespace Paper7.NativeDfsActive.Control
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped BigOperators

private theorem budget (c e H h J j B b:ℕ):PolyBound
    (fun n=>c*(n+1)^e+H*(n+1)^h+J*(n+1)^j+B*(n+1)^b):=by
  repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow

attribute [local irreducible] operations

theorem kernel (node:Routine):∃z:Routine,∃C e:ℕ,∀{x y t W},Transfer node x y t W →
    let P:=C*(x.length+1)^e
    ∃u≤P+t,z.takes x y.code u (P+W):=by
  have each_ (i:Fin 9):∃r:Routine,∃A d:ℕ,∀a:(operations i).Arg,
      let n:=(operations i).src a;let P:=A*(n.length+1)^d
      ∃t≤P,r.takes n ((operations i).event a).code t P:=by
    obtain ⟨D,o,A,e,go⟩:=(operations i).run
    exact ⟨⟨D,o⟩,A,e,go⟩
  choose op A d handled using each_
  let all_:Fin 10→Routine:=Fin.cases node op
  obtain ⟨front,H,h,select⟩:=tagged node all_
  obtain ⟨R,r,J,j,replay⟩:=resumed
  let back:Routine:=⟨R,r⟩
  obtain ⟨z,B,b,bit⟩:=marked front back
  let c:ℕ:=∑i,A i
  let e:ℕ:=∑i,d i
  have capC (i:Fin 9):A i≤c:=Finset.single_le_sum (fun k _=>Nat.zero_le (A k)) (Finset.mem_univ i)
  have capD (i:Fin 9):d i≤e:=Finset.single_le_sum (fun k _=>Nat.zero_le (d k)) (Finset.mem_univ i)
  obtain ⟨C,k,pays⟩:=budget c e H h J j B b
  refine ⟨z,C,k,?_⟩
  intro x y t W ins
  cases ins with
  | nodeCall x evt t W called=>
    let arg:=Fields.unary 0++x;let n:=(wrap .node x).length
    have size:x.length≤n:=by change x.length≤(false::false::x).length;simp only [List.length_cons];omega
    have sub:arg.length≤n:=by change (false::x).length≤(false::false::x).length;simp only [List.length_cons];omega
    obtain ⟨u,hu,ru⟩:=select (0:Fin 10) x y.code t W called
    obtain ⟨v,hv,rv⟩:=bit false arg y.code u (H*(x.length+1)^h+W) ru
    have ph:=Nat.mul_le_mul_left H (Nat.pow_le_pow_left (Nat.add_le_add_right size 1) h)
    have pb:=Nat.mul_le_mul_left B (Nat.pow_le_pow_left (Nat.add_le_add_right sub 1) b)
    have payment:c*(n+1)^e+H*(n+1)^h+J*(n+1)^j+B*(n+1)^b≤C*(n+1)^k:=pays n
    exact ⟨v,by change v≤C*(n+1)^k+t;omega,space_mono rv (by change _≤C*(n+1)^k+W;omega)⟩
  | stage i a=>
    let x:=(operations i).src a;let evt:=(operations i).event a
    let arg:=Fields.unary i.succ.val++x;let n:=(false::arg).length;let P:=A i*(x.length+1)^(d i)
    have sub:arg.length≤n:=Nat.le_succ _
    have size:x.length≤n:=by change x.length≤(Fields.unary i.succ.val++x).length+1;rw [List.length_append];omega
    obtain ⟨u,hu,run_⟩:=handled i a
    obtain ⟨v,hv,rv⟩:=select i.succ x evt.code u P run_
    obtain ⟨w,hw,rw_⟩:=bit false arg evt.code v (H*(x.length+1)^h+P) rv
    have lower:(x.length+1)^(d i)≤(n+1)^e:=(Nat.pow_le_pow_left (Nat.add_le_add_right size 1) _).trans
      (Nat.pow_le_pow_right (Nat.zero_lt_succ _) (capD i))
    have cost:P≤c*(n+1)^e:=Nat.mul_le_mul (capC i) lower
    change u≤P at hu
    have ph:=Nat.mul_le_mul_left H (Nat.pow_le_pow_left (Nat.add_le_add_right size 1) h)
    have pb:=Nat.mul_le_mul_left B (Nat.pow_le_pow_left (Nat.add_le_add_right sub 1) b)
    have payment:c*(n+1)^e+H*(n+1)^h+J*(n+1)^j+B*(n+1)^b≤C*(n+1)^k:=pays n
    exact ⟨w,by change w≤C*(n+1)^k+0;omega,space_mono rw_ (by change _≤C*(n+1)^k+0;omega)⟩
  | returned a=>
    let x:=resumeBody a;let n:=a.source.length;let P:=J*(x.length+1)^j
    have sub:x.length≤n:=Nat.le_succ _
    obtain ⟨u,hu,run_⟩:=replay a
    obtain ⟨w,hw,rw_⟩:=bit true x a.out.code u P run_
    have ph:=Nat.mul_le_mul_left J (Nat.pow_le_pow_left (Nat.add_le_add_right sub 1) j)
    have pb:=Nat.mul_le_mul_left B (Nat.pow_le_pow_left (Nat.add_le_add_right sub 1) b)
    change u≤P at hu
    have payment:c*(n+1)^e+H*(n+1)^h+J*(n+1)^j+B*(n+1)^b≤C*(n+1)^k:=pays n
    exact ⟨w,by change w≤C*(n+1)^k+0;dsimp only [P] at *;omega,space_mono rw_ (by change _≤C*(n+1)^k+0;dsimp only [P];omega)⟩

end Paper7.NativeDfsActive.Control
#print axioms Paper7.NativeDfsActive.Control.kernel
