import Paper7.GlobalTaylorTerms
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Divisibility.Basic

/-! Positive-degree coefficients are cleared by the degree-th power of
the accumulated product of the denominators of the actual operands. -/
namespace Paper7.GlobalTaylor
variable {I:Type}

def Clean (q:ℕ) (u:Terms I):Prop:=∀a∈u,a.2.den∣q^a.1.length
def Order (i:ℕ) (u:Terms I):Prop:=∀a∈u,i≤a.1.length

theorem clean_mono {q r:ℕ} {u:Terms I} (h:q∣r) (v:Clean q u):Clean r u:=
  fun a ha=>(v a ha).trans (pow_dvd_pow_of_dvd h _)
theorem clean_add {q:ℕ} {u v:Terms I} (a:Clean q u) (b:Clean q v):Clean q (u++v):=
  fun x hx=>(List.mem_append.mp hx).elim (a x) (b x)
theorem order_add {j:ℕ} {u v:Terms I} (a:Order j u) (b:Order j v):Order j (u++v):=
  fun x hx=>(List.mem_append.mp hx).elim (a x) (b x)
theorem clean_trim {q d:ℕ} {u:Terms I} (h:Clean q u):Clean q (trim d u):=fun a ha=>h a (List.mem_filter.mp ha).1
theorem order_trim {q d:ℕ} {u:Terms I} (h:Order q u):Order q (trim d u):=fun a ha=>h a (List.mem_filter.mp ha).1

theorem clean_times {q:ℕ} {u v:Terms I} (hu:Clean q u) (hv:Clean q v):Clean q (times u v):=by
  rintro t ht;obtain ⟨a,ha,inside⟩:=List.mem_flatMap.mp ht;obtain ⟨b,hb,rfl⟩:=List.mem_map.mp inside
  change (a.2*b.2).den∣q^(a.1++b.1).length;rw [List.length_append,pow_add]
  exact (Rat.mul_den_dvd ..).trans (Nat.mul_dvd_mul (hu _ ha) (hv _ hb))
theorem order_times {i j:ℕ} {u v:Terms I} (hu:Order i u) (hv:Order j v):Order (i+j) (times u v):=by
  intro t ht;obtain ⟨a,ha,inside⟩:=List.mem_flatMap.mp ht;obtain ⟨b,hb,rfl⟩:=List.mem_map.mp inside
  change _≤(a.1++b.1).length;rw [List.length_append];exact Nat.add_le_add (hu _ ha) (hv _ hb)
theorem order_pw {u:Terms I} (hu:Order 1 u) (j:ℕ):Order j (pw u j):=by
  induction j with
  | zero=>exact fun _ _=>Nat.zero_le _
  | succ j ih=>simpa only [pw,Nat.add_comm 1 j] using order_times hu ih

theorem clean_pw {q:ℕ} {u:Terms I} (hu:Clean q u) (j:ℕ):Clean q (pw u j):=by
  induction j with
  | zero=>intro a ha;obtain rfl:=List.mem_singleton.mp ha;simp
  | succ j ih=>exact clean_times hu ih

theorem order_scale {i:ℕ} (c:ℚ) {u:Terms I} (hu:Order i u):Order i (scale c u):=by
  intro t ht;obtain ⟨a,ha,rfl⟩:=List.mem_map.mp ht;exact hu a ha

theorem clean_scale {q d:ℕ} (c:ℚ) {u:Terms I} (hu:Clean q u) (h:∀a∈u,c.den∣d^a.1.length):Clean (q*d) (scale c u):=by
  intro t ht;obtain ⟨a,ha,rfl⟩:=List.mem_map.mp ht
  change (c*a.2).den∣(q*d)^a.1.length;rw [mul_pow,Nat.mul_comm (q^_)]
  exact (Rat.mul_den_dvd ..).trans (Nat.mul_dvd_mul (h _ ha) (hu _ ha))

theorem clean_neg {q:ℕ} {u:Terms I} (hu:Clean q u):Clean q (scale (-1) u):=by
  intro t ht;obtain ⟨a,ha,rfl⟩:=List.mem_map.mp ht
  change ((-1:ℚ)*a.2).den∣_;simpa only [neg_one_mul,Rat.neg_den] using hu a ha

def geo (b:ℚ) (u:Terms I):ℕ→Terms I
  | 0=>[]
  | j+1=>geo b u j++scale (b*(-b)^(j+1)) (pw u (j+1))

theorem order_geo (b:ℚ) {u:Terms I} (hu:Order 1 u) (cap:ℕ):Order 1 (geo b u cap):=by
  induction cap with
  | zero=>simp [geo,Order]
  | succ j ih=>exact order_add ih (order_scale _ (fun a ha=>(Nat.le_add_left 1 j).trans (order_pw hu (j+1) a ha)))

theorem clean_geo {q:ℕ} (b:ℚ) {u:Terms I} (hc:Clean q u) (hu:Order 1 u) (cap:ℕ):Clean (q*b.den^2) (geo b u cap):=by
  induction cap with
  | zero=>simp [geo,Clean]
  | succ j ih=>
    apply clean_add ih;apply clean_scale _ (clean_pw hc (j+1));intro a ha
    have deg:=order_pw hu (j+1) a ha
    have powDiv: b.den^(j+2)∣(b.den^2)^a.1.length:=by rw [←pow_mul];exact pow_dvd_pow _ (by omega)
    apply (Rat.mul_den_dvd ..).trans
    simpa only [Rat.den_pow,Rat.neg_den,pow_succ' b.den (j+1)] using powDiv

structure Jet (I:Type) where
  origin:ℚ
  tail:Terms I

def xJet (i:I):Jet I:=⟨0,[([i],1)]⟩
def cJet (c:ℚ):Jet I:=⟨c,[]⟩
def addJet (a b:Jet I):Jet I:=⟨a.origin+b.origin,a.tail++b.tail⟩
def subJet (a b:Jet I):Jet I:=⟨a.origin-b.origin,a.tail++scale (-1) b.tail⟩
def mulJet (cap:ℕ) (a b:Jet I):Jet I:=⟨a.origin*b.origin,scale a.origin b.tail++scale b.origin a.tail++trim cap (times a.tail b.tail)⟩
def invJet (cap:ℕ) (a:Jet I):Jet I:=⟨a.origin⁻¹,trim cap (geo a.origin⁻¹ a.tail cap)⟩

theorem mul_clear (cap q:ℕ) (a b:Jet I) (ha:Clean q a.tail) (hb:Clean q b.tail) (oa:Order 1 a.tail) (ob:Order 1 b.tail):
    Clean (q*(a.origin.den*b.origin.den)) (mulJet cap a b).tail:=by
  let d:=a.origin.den*b.origin.den
  refine clean_add (clean_add (clean_scale _ hb ?_) (clean_scale _ ha ?_)) ?_
  · intro x hx;exact (dvd_mul_right a.origin.den b.origin.den).trans (dvd_pow_self d (by have h:=ob x hx;omega))
  · intro x hx;exact (dvd_mul_left b.origin.den a.origin.den).trans (dvd_pow_self d (by have h:=oa x hx;omega))
  · exact clean_mono (dvd_mul_right ..) (clean_trim (clean_times ha hb))

end Paper7.GlobalTaylor
#print axioms Paper7.GlobalTaylor.mul_clear
#print axioms Paper7.GlobalTaylor.clean_geo
