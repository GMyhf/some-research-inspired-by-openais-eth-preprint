import Paper7.AlgebraPermissionUniversalBundleAllocation
import Paper7.AlgebraPermissionUniversalLinearSize

/-! The true source scale supplies the conditional-expectation
allocation with no class-capacity oracle. Its short label words are
shared within bundles and its physical columns remain distinct. -/
namespace Paper7.PermissionUniversalLinearAllocation
open SourceSeats ExposureSeats PermissionUniversalLinearSize PermissionUniversalSchedule
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {E V B:Type} [Fintype E] [Fintype V] [Fintype B] [DecidableEq V] [DecidableEq B]
  (own:E×Bool→V) (bundle:E→B) (g h:Fin 64)

theorem candidates (j:ℕ):Fintype.card (MainLayout.Label (Fin j) (Fin 64))=classes j:=by
  simp only [MainLayout.Label,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,classes]
  rw [show (64:ℕ)*64=2^12 by decide,←pow_mul]

theorem short (j:ℕ):classes (j+2)=classes j*64^4:=by
  unfold classes;rw [show 12*(j+2)=12*j+24 by omega,pow_add];norm_num

theorem verified (s Δ:ℕ) (hl:∀v,Fintype.card {e:E×Bool // own e=v}≤Δ)
    (hr:∀u,Fintype.card {e:E×Bool // bundle e.1=u}≤Δ)
    (degree:Δ^2≤mass (exp s (Fintype.card (E×Bool)))):
    let m:=Fintype.card (E×Bool)
    let lm:=exp s m
    let a:=width s m
    let k:=a-2
    let b:=copies lm a
    ∃l:V→Word (k+2) 64,∃c:B→Word (k+2) 64,∃slots:E×Bool↪Segment k 64 b,
      (∀v,l v 0=g) ∧ (∀u,c u 0=g) ∧ (∀v,l v 1=h) ∧ (∀u,c u 1=h) ∧
      (∀e,Core (cell (seat (slots e) 0))) ∧ ∀e,cell (seat (slots e) 0)=(l (own e),c (bundle e.1)):=by
  let m:=Fintype.card (E×Bool)
  let lm:=exp s m
  let a:=width s m
  let k:=a-2
  let b:=copies lm a
  let H:=load lm a
  have ak:k+2=a:=Nat.sub_add_cancel (powers s m).1
  have whole:H*classes a=mass lm:=factors lm a (powers s m).2.1
  have more:classes a=classes k*64^4:=by rw [←ak,short]
  have ds:8*m≤H*classes k:=by
    apply Nat.le_of_mul_le_mul_right (c:=64^4) _ (by decide)
    calc 8*m*64^4=8*64^4*m:=by ring
         _≤mass lm:=(prices s m).1
         _=H*classes k*64^4:=by rw [←whole,more,Nat.mul_assoc]
  have pos:0<classes k:=Nat.two_pow_pos _
  have density:(m:ℚ)/Fintype.card (MainLayout.Label (Fin k) (Fin 64))≤(H:ℚ)/8:=by
    rw [candidates];apply (div_le_div_iff₀ (by exact_mod_cast pos) (by norm_num)).mpr
    exact_mod_cast (show m*8≤H*classes k by omega)
  have v:=(prices s m)
  have vr:=variance v.2.1 degree v.2.2.1 whole (Nat.two_pow_pos _)
  apply PermissionUniversalBundleAllocation.allocate own bundle g h Δ hl hr
  · change (m:ℚ)/Fintype.card (MainLayout.Label (Fin k) (Fin 64))≤(b*4*2^(k+2):ℕ)/8
    rw [ak];exact density
  · change (2:ℚ)*m*Δ≤(((b*4*2^(k+2):ℕ):ℚ)/8)^2
    rw [ak];exact vr

#print axioms verified
end Paper7.PermissionUniversalLinearAllocation
