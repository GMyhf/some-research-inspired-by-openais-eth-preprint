import Paper7.AlgebraPermissionUniversalSchedule
import Paper7.AlgebraPermissionUniversalAux

/-! The original linear-size choice of logarithm in U5b. Its absolute
small-size floor is fixed once. The measured augmented graph implies
the independent density and squared collision inequalities. -/
namespace Paper7.PermissionUniversalLinearSize
open PermissionUniversalSchedule
def constant:ℕ:=512*64^4
def base (s m:ℕ):ℕ:=s+m+2
def exp (s m:ℕ):ℕ:=max 131072 (Nat.clog 2 (constant*base s m))
def width (s m:ℕ):ℕ:=2*(exp s m/131072)
def classes (a:ℕ):ℕ:=2^(12*a)
def load (lm a:ℕ):ℕ:=copies lm a*4*2^a

theorem bounds (s m:ℕ):
    131072≤exp s m ∧ constant*base s m≤2^(exp s m) ∧
    2^(exp s m)≤(2^131072+2*constant)*base s m:=by
  have hlo:constant*base s m≤2^(Nat.clog 2 (constant*base s m)):=Nat.le_pow_clog (by decide) _
  have pos:0<base s m:=by unfold base;omega
  have non:1<constant*base s m:=by unfold constant;omega
  have hcl:0<Nat.clog 2 (constant*base s m):=Nat.clog_pos (by decide) non
  have before_:2^(Nat.clog 2 (constant*base s m)-1)<constant*base s m:=
    (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega)
  have less:2^(Nat.clog 2 (constant*base s m))<(2*constant)*base s m:=by
    have eq:2^(Nat.clog 2 (constant*base s m))=2^(Nat.clog 2 (constant*base s m)-1)*2:=by
      rw [←pow_succ];congr 1;omega
    rw [eq];nlinarith
  have lower:Nat.clog 2 (constant*base s m)≤exp s m:=Nat.le_max_right _ _
  refine ⟨Nat.le_max_left _ _,hlo.trans (Nat.pow_le_pow_right (by decide) lower),?_⟩
  rw [exp];rcases le_total 131072 (Nat.clog 2 (constant*base s m)) with yes|no
  · rw [max_eq_right yes];exact less.le.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  · rw [max_eq_left no];exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ pos)

theorem powers (s m:ℕ):
    2≤width s m ∧ 13*width s m+4≤exp s m ∧ 48*width s m≤exp s m-2:=by
  have :=(bounds s m).1
  unfold width;omega

theorem factors (lm a:ℕ) (space:13*a+4≤lm):load lm a*classes a=mass lm:=by
  unfold load copies classes mass
  rw [show (4:ℕ)=2^2 by decide]
  conv_lhs=>rw [Nat.mul_assoc 3, Nat.mul_assoc 3, Nat.mul_assoc 3]
  congr 1;rw [←pow_add,←pow_add,←pow_add];congr 1;omega

theorem prices (s m:ℕ):
    8*64^4*m≤mass (exp s m) ∧ 128*m≤mass (exp s m) ∧
    classes (width s m)^4≤mass (exp s m) ∧
    mass (exp s m)≤(3*(2^131072+2*constant))*base s m:=by
  have h:=bounds s m
  have eq:2^(exp s m)=2^(exp s m-2)*4:=by rw [show (4:ℕ)=2^2 by decide,←pow_add];congr 1;omega
  have den:=h.2.1;rw [eq] at den;unfold constant base at den
  have cls:classes (width s m)^4≤2^(exp s m-2):=by
    unfold classes;rw [←pow_mul];apply Nat.pow_le_pow_right (by decide)
    have :=(powers s m).2.2;omega
  unfold mass;refine ⟨by omega,by omega,by omega,?_⟩
  rw [Nat.mul_assoc];exact Nat.mul_le_mul_left 3 ((Nat.pow_le_pow_right (by decide) (Nat.sub_le _ 2)).trans h.2.2)

theorem source_log (s m:ℕ) (even_:2*(m/2)=m):
    Nat.clog 2 (mass (exp s m)+s-m)=exp s m:=by
  have h:=bounds s m
  have eq:2^(exp s m)=2^(exp s m-2)*4:=by rw [show (4:ℕ)=2^2 by decide,←pow_add];congr 1;omega
  have den:=h.2.1;rw [eq] at den;unfold constant base at den
  have out:=(use_log (lam:=exp s m) (s:=s) (h:=m/2) (by omega) (by omega)).2.2
  simpa only [padded,even_] using out

theorem degree (h d:ℕ) (hd:2≤d) (upper:d≤h+3) (hpos:0<h):
    (4*d-2)^2≤64*((4*d-2)*h+1):=by
  have eq:(4*d-2)+2=4*d:=by omega
  have a:4*d-2≤16*h:=by omega
  nlinarith only [Nat.mul_le_mul_left (4*d-2) a]

theorem variance {M m Δ D H:ℕ} (pay:128*m≤M) (cap:Δ^2≤M) (many:D^4≤M) (total:H*D=M) (pos:0<D):
    (2:ℚ)*m*Δ≤((H:ℚ)/8)^2:=by
  have pow_:(D^2*Δ)^2≤M^2:=by calc
    _=D^4*Δ^2:=by ring
    _≤M*M:=Nat.mul_le_mul many cap
    _=M^2:=by ring
  have fine:D^2*Δ≤M:=by nlinarith only [pow_]
  have bound:=Nat.mul_le_mul pay fine
  have reduced:128*m*Δ≤H^2:=by
    apply Nat.le_of_mul_le_mul_right (c:=D^2) _ (by positivity)
    calc 128*m*Δ*D^2=(128*m)*(D^2*Δ):=by ring
         _≤M*M:=bound
         _=H^2*D^2:=by rw [←total];ring
  have rq:(128:ℚ)*m*Δ≤(H:ℚ)^2:=by exact_mod_cast reduced
  nlinarith only [rq]

#print axioms prices
#print axioms source_log
#print axioms variance
end Paper7.PermissionUniversalLinearSize
