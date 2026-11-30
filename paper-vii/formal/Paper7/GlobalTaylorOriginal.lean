import Paper7.GlobalTaylorCorner
import Paper7.GlobalTaylorDegree
import Paper7.GlobalTaylorUniform
import Paper7.GlobalTaylorIsolation
import Paper7.GlobalSlotSparse

/-! Exact recovery from the original sparse evaluations of a single
rational register program. Degree, common denominator, and height belong
to its Taylor polynomial; samples come directly from its rational run. -/
noncomputable section
namespace Paper7.GlobalTaylor
open SharedCircuit GlobalSlot NumericalPrecision Dyadic MvPolynomial
open scoped Classical BigOperators
variable {I J:Type} [Fintype J]

def direction (s:J↪I) (b:I→J) (u:J→Bool) (i:I):ℤ:=if s (b i)=i ∧ u (b i)=true then 1 else 0

omit [Fintype J] in
theorem sparse_direction (s:J↪I) (b:I→J) (h:ℕ) (u:J→Bool):
    (fun i=>(2:ℚ)^h*(direction s b u i:ℚ))=sparse s b (fun _=>h) u:=by
  funext i;by_cases eq_:s (b i)=i <;>cases t:u (b i) <;>simp [sparse,point,direction,eq_,t]

theorem uniform_volume (h:ℕ):volume (fun _:J=>h)=Fintype.card J*h:=by simp [volume]

theorem actual_congruence {n:ℕ} (prog:Program (Gate I) n) (clean:legal 0 prog) (i:Fin n)
    (s:J↪I) (b:I→J) (hb:∀j,b (s j)=j) (T:ℚ) (k h p:ℕ) (dpos:0<Fintype.card J) (kpos:0<k)
    (scale:k+(Fintype.card J+1)*padicValNat 2 (Q prog)≤h) (guard:Fintype.card J*h+k≤p)
    (samples:∀u,Error rational p (run (sparse s b (fun _=>h) u) prog i) (targetCorner (fun _:J=>h) T u)):
    Error rational k (SlotCoeff s (polynomial (jet (Fintype.card J) prog i))) T:=by
  let d:=Fintype.card J;let e:=padicValNat 2 (Q prog);let t:ℚ:=(2:ℚ)^h/Q prog;let cut:=d*h+k
  have posQ:0<Q prog:=(products prog).1
  have little:e≤(d+1)*e:=by exact Nat.le_mul_of_pos_left e (by omega)
  have ss:k+(d+1)*e≤h:=scale
  have near:At rational ((h:ℤ)-e) t:=(Local.scale_value posQ h).ge
  have hr:1≤(h:ℤ)-e:=by omega
  have loss:(cut:ℤ)≤((d+1:ℕ):ℤ)*((h:ℤ)-e):=by
    have hh:(k:ℤ)+((d:ℤ)+1)*(e:ℤ)≤(h:ℤ):=by exact_mod_cast ss
    dsimp [cut];nlinarith
  have all_ (u:J→Bool):Error rational cut (eval (sparse s b (fun _=>h) u) (polynomial (jet d prog i))) (targetCorner (fun _:J=>h) T u):=by
    have rr:=Local.numeric_remainder prog clean (direction s b u) t hr near d i
    change Error rational _ (jetValue (Local.input _ _ t) _) (run (Local.input _ _ t) prog i) at rr
    have inp:Local.input (direction s b u) (Q prog) t=sparse s b (fun _=>h) u:=(Local.ordinary_input _ posQ h).trans (sparse_direction ..)
    rw [inp] at rr;rw [eval_polynomial]
    exact error_trans rational (error_mono rational loss rr) (error_mono rational (by exact_mod_cast guard) (samples u))
  have out:=sparse_degree rational normalized s b hb (fun _=>h) cut _ T (degree_bound d dpos prog i) all_
  rw [uniform_volume] at out
  have dif:(cut:ℤ)-(d*h:ℕ)=k:=by dsimp [cut];ring
  change Error rational ((cut:ℤ)-(d*h:ℕ)) _ _ at out;rwa [dif] at out

theorem operand_exact {n:ℕ} (prog:Program (Gate I) n) (clean:legal 0 prog) (i:Fin n)
    (s:J↪I) (b:I→J) (hb:∀j,b (s j)=j) (T:ℤ) (H:ℚ) (ht:|(T:ℚ)|≤H) (k h p:ℕ) (dpos:0<Fintype.card J) (kpos:0<k)
    (height:(oddPart (Q prog):ℚ)^(Fintype.card J)*((R prog)^(Fintype.card J)+H)<(2:ℚ)^k)
    (scale:k+(Fintype.card J+1)*padicValNat 2 (Q prog)≤h) (guard:Fintype.card J*h+k≤p)
    (samples:∀u,Error rational p (run (sparse s b (fun _=>h) u) prog i) (targetCorner (fun _:J=>h) (T:ℚ) u)):
    SlotCoeff s (polynomial (jet (Fintype.card J) prog i))=(T:ℚ):=by
  have a:=actual_congruence prog clean i s b hb (T:ℚ) k h p dpos kpos scale guard samples
  let α: I→₀ℕ:=(ones J).embDomain s
  have deg:α.degree=Fintype.card J:=(embedded_degree s _).trans degree_ones
  have pos:0<Q prog:=(products prog).1
  have bound:=coefficients (Fintype.card J) prog i α (by omega)
  dsimp only at bound;rw [deg] at bound
  exact isolate _ T (Q prog) _ _ _ k pos (split_two _) (rational_natural _ pos.ne').ge bound.1 _ H bound.2 ht height a

theorem uniform_exact {n:ℕ} (prog:Program (Gate I) n) (clean:legal 0 prog) (i:Fin n) (B:ℕ)
    (width:∀x∈traceData prog,x.num.natAbs≤2^B ∧ x.den≤2^B)
    (s:J↪I) (b:I→J) (hb:∀j,b (s j)=j) (T:ℤ) (H:ℚ) (ht:|(T:ℚ)|≤H) (k h p:ℕ) (dpos:0<Fintype.card J) (kpos:0<k)
    (height:(oddPart (lcmList (traceData prog)):ℚ)^((2*n)*Fintype.card J)*((K B:ℚ)^((n+2)*Fintype.card J)+H)<(2:ℚ)^k)
    (scale:k+(Fintype.card J+1)*((2*n)*padicValNat 2 (lcmList (traceData prog)))≤h)
    (guard:Fintype.card J*h+k≤p)
    (samples:∀u,Error rational p (run (sparse s b (fun _=>h) u) prog i) (targetCorner (fun _:J=>h) (T:ℚ) u)):
    SlotCoeff s (polynomial (jet (Fintype.card J) prog i))=(T:ℚ):=by
  let D0:=lcmList (traceData prog);let E:=2*n;let d:=Fintype.card J
  let o:=oddPart D0;let e:=padicValNat 2 D0
  let α: I→₀ℕ:=(ones J).embDomain s
  have deg:α.degree=d:=(embedded_degree s _).trans degree_ones
  have pos:0<D0:=lcm_pos _;have pwr:0<D0^E:=pow_pos pos _
  have mag (x:ℚ) (hx:x∈traceData prog):|x|≤(2:ℚ)^B:=(NativeRational.absolute_le_numerator x).trans (by exact_mod_cast (width x hx).1)
  have down:Q prog∣D0^E:=(uniform_prefix prog D0 B (fun _ h=>divides_lcm h) mag).1
  have exp_:padicValNat 2 (D0^E)=E*e:=padicValNat.pow E pos.ne'
  have ee:padicValNat 2 (Q prog)≤E*e:=by rw [←exp_];exact (padicValNat_dvd_iff_le pwr.ne').mp (pow_padicValNat_dvd.trans down)
  have bounds:=uniform_coeff prog B width d i α (by omega)
  dsimp only at bounds;rw [deg] at bounds
  have den:(coeff α (polynomial (jet d prog i))).den∣(D0^E)^d:=by rw [←pow_mul];exact bounds.2.1
  have ds:D0^E=2^(E*e)*o^E:=by calc D0^E=(2^e*o)^E:=congrArg (·^E) (split_two _)
                                    _=_:=by rw [mul_pow,←pow_mul,Nat.mul_comm e E]
  have val_:At rational (E*e:ℕ) ((D0^E:ℕ):ℚ):=by rw [←exp_];exact (rational_natural _ pwr.ne').ge
  have aa:=actual_congruence prog clean i s b hb (T:ℚ) k h p dpos kpos
    ((Nat.add_le_add_left (Nat.mul_le_mul_left _ ee) k).trans scale) guard samples
  apply isolate _ T (D0^E) (o^E) (E*e) d k pwr ds val_ den _ H bounds.2.2 ht _ aa
  simpa only [Nat.cast_pow,←pow_mul] using height

end Paper7.GlobalTaylor
#print axioms Paper7.GlobalTaylor.operand_exact
#print axioms Paper7.GlobalTaylor.uniform_exact
