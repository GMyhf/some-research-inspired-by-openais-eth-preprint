import Paper7.AlgebraPermissionFixedSeats
import Paper7.PermissionBareWordDigit

/-! Explicit radix encodings for the original whole packets. The change
of orientation on a vacant packet exchanges just the two low radix-64
digits, retaining both tails and the complete copy address. -/
namespace Paper7.PermissionRightPageNumber
open SourceSeats ExposureSeats PermissionUniversalSeats
abbrev A (k:ℕ):=64^(k+2)
abbrev C (b:ℕ):=b*4
def zero_ (k:ℕ):Word (k+2) 64:=fun _=>0
def pageEquiv (k b:ℕ):Page (k+2) 64 b≃Fin ((A k*A k)*C b):=
  (Equiv.prodCongr ((Equiv.prodCongr finFunctionFinEquiv finFunctionFinEquiv).trans finProdFinEquiv)
    finProdFinEquiv).trans finProdFinEquiv
def num (p:Page (k+2) 64 b):ℕ:=(pageEquiv k b p).val
def addr (A C U V j:ℕ):=(U*A+V)*C+j
def low (u v:ℕ):=u-u%64+v%64
def flip_ (A C p:ℕ):ℕ:=
  let u:=p/C/A;let v:=p/C%A;addr A C (low u v) (low v u) (p%C)

theorem numbered (p:Page (k+2) 64 b):num p=
    addr (A k) (C b) (finFunctionFinEquiv p.1.1).val (finFunctionFinEquiv p.1.2).val (finProdFinEquiv p.2).val:=by
  let U:=(finFunctionFinEquiv p.1.1).val;let V:=(finFunctionFinEquiv p.1.2).val;let j:=(finProdFinEquiv p.2).val
  change j+C b*(V+A k*U)=(U*A k+V)*C b+j;ring

theorem digits (c:Cell (k+2) 64):
    (finFunctionFinEquiv (swapZero c).1).val=low (finFunctionFinEquiv c.1).val (finFunctionFinEquiv c.2).val ∧
    (finFunctionFinEquiv (swapZero c).2).val=low (finFunctionFinEquiv c.2).val (finFunctionFinEquiv c.1).val:=by
  have head (w:Word (k+2) 64):(finFunctionFinEquiv w).val%64=(w 0).val:=by
    simpa only [Fin.val_zero,pow_zero,Nat.div_one] using PermissionBareWordDigit.read_word w 0
  have split_ (w:Word (k+2) 64):(finFunctionFinEquiv w).val=(w 0).val+∑i:Fin (k+1),(w i.succ).val*64^i.succ.val:=by
    rw [finFunctionFinEquiv_apply,Fin.sum_univ_succ];simp
  unfold low;simp only [head]
  simp only [split_,swapZero,Fin.succ_ne_zero,if_false,ite_true]
  omega

theorem coords {U V j A C:ℕ} (c:0<C) (a:0<A) (hv:V<A) (hj:j<C):
    let p:=addr A C U V j
    p/C/A=U ∧ p/C%A=V ∧ p%C=j:=by
  have d:(U*A+V)*C+j=C*(U*A+V)+j:=by rw [Nat.mul_comm _ C]
  have v:U*A+V=A*U+V:=by rw [Nat.mul_comm U A]
  have cut:addr A C U V j/C=U*A+V:=by rw [addr,d,Nat.mul_add_div c,Nat.div_eq_of_lt hj,Nat.add_zero]
  dsimp only;rw [cut]
  exact ⟨by rw [v,Nat.mul_add_div a,Nat.div_eq_of_lt hv,Nat.add_zero],
    by rw [v,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hv],
    by rw [addr,d,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hj]⟩

theorem flipped (p:Page (k+2) 64 b):num (flipPage p)=flip_ (A k) (C b) (num p):=by
  let U:=(finFunctionFinEquiv p.1.1).val;let V:=(finFunctionFinEquiv p.1.2).val;let j:=(finProdFinEquiv p.2).val
  have hj:j<C b:=(finProdFinEquiv p.2).isLt
  obtain ⟨u,v,c⟩:=coords (U:=U) (show 0<C b by omega) (Nat.pow_pos (by decide:0<64)) (finFunctionFinEquiv p.1.2).isLt hj
  have h:=digits p.1
  rw [numbered p,flip_,u,v,c,numbered]
  change addr _ _ (finFunctionFinEquiv (swapZero p.1).1).val (finFunctionFinEquiv (swapZero p.1).2).val j=_
  rw [h.1,h.2]

def assign (b h:ℕ) (room:2*h≤C b):Fin h×Bool↪Copies b:=
  let e:=((Equiv.prodCongr (Equiv.refl (Fin h)) PermissionFixedSeats.boolCode).trans finProdFinEquiv).toEmbedding
  e.trans ((Fin.castLEEmb (by simpa only [Nat.mul_comm h] using room)).trans finProdFinEquiv.symm.toEmbedding)
theorem reserved (room:2*h≤C b) (i:Fin h) (s:Bool):num (PermissionUniversalSeats.page (zero_ k) (assign b h room) (i,s))=2*i.val+s.toNat:=by
  have zero:(finFunctionFinEquiv (zero_ k)).val=0:=by simp [zero_]
  rw [numbered]
  change ( _ * A k + _ )*C b+(finProdFinEquiv (finProdFinEquiv.symm _)).val=_
  rw [Equiv.apply_symm_apply]
  change ((finFunctionFinEquiv (zero_ k)).val*A k+(finFunctionFinEquiv (zero_ k)).val)*C b+
    ((PermissionFixedSeats.boolCode s).val+2*i.val)=_
  rw [zero];cases s <;> simp [PermissionFixedSeats.boolCode,Nat.add_comm]

theorem vacancy (room:2*h≤C b) (p:Page (k+2) 64 b):
    p∉Set.range (PermissionUniversalSeats.page (zero_ k) (assign b h room)) ↔ 2*h≤num p:=by
  constructor
  · intro miss;by_contra! lt
    let i:Fin h:=⟨num p/2,by omega⟩;let s:=decide (num p%2=1)
    have bit_:s.toNat=num p%2:=by by_cases hi:num p%2=1 <;> simp [s,hi];omega
    apply miss;refine ⟨(i,s),(pageEquiv k b).injective (Fin.ext ?_)⟩
    change num _=num p;rw [reserved,bit_];change 2*(num p/2)+num p%2=num p;exact Nat.div_add_mod .. 
  · intro place ⟨⟨i,s⟩,e⟩
    have n:2*i.val+s.toNat=num p:=(reserved (k:=k) room i s).symm.trans (congrArg num e)
    have small:=i.isLt
    cases s <;> simp only [Bool.toNat_false,Bool.toNat_true] at n <;> omega

#print axioms flipped
#print axioms vacancy
end Paper7.PermissionRightPageNumber
