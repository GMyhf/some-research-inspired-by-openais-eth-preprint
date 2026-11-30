import Paper7.OrdinaryMenuSourceEndpoints
import Paper7.OrdinaryMenuPhysicalModulus
import Paper7.NativeGraphActiveDegrees
import Paper7.NativePublicNumberFiles

/-! Recover the root logarithm from the number of records of the very
same signed extension. The internal dyadic schedule has precisely its
printed mesh exponent, level, extension degree and first modulus. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.Layout
open NativeNetwork NativePackets SourceSeats SourceHost SourceFormula SourceFilling NativeDfsControl NativeDfsControl.Files
open NativeValueOracle WordClass.Physical MainUniform.Numbers NativePublicNumbers
open NativePhysicalSlots PermissionModulusSchedule
open scoped Classical
attribute [local irreducible] Prints Computes
def scale(q:Layout):ℕ:=2^(lam q.p)
def minimum(δ:ℕ):ℕ:=max (SourceSchedule.cutoff δ) (1000*Nat.clog 2 (δ+1))
theorem level_(p:Formula):SourceSchedule.level (s0 p) (M0 p)=lam p:=by
  change Nat.clog 2 (64*(s0 p+length_ p*2+2))=Nat.clog 2 (64*(s0 p+2*length_ p+2))
  rw [Nat.mul_comm (length_ p)]
theorem whole(q:Layout):q.M=M0 q.p+q.fresh*2+q.marked*2:=by
  let e:=q.places_.name.trans (MarkedSeats.wire (halves (h:=q.h) q.pos) q.baseGraph_
    (base (sideOwner q.p.F) (rows q.p) (cols q.p) q.room (places q.p)))
  change q.M=q.allNames.n
  exact (Fintype.card_fin _).symm.trans ((Fintype.card_congr e).trans q.allNames.length_eq.symm)
theorem balance(q:Layout):q.variables_+M0 q.p=q.M+s0 q.p:=by
  rw [whole];unfold variables_ baseV;omega
theorem real_mass(q:Layout)(δ:ℕ)(big:SourceSchedule.cutoff δ≤lam q.p):q.M=SourceSchedule.physical (lam q.p):=by
  have high:4+13*SourceSchedule.bits (lam q.p)≤lam q.p:=by
    dsimp only [SourceSchedule.bits,SourceSchedule.cutoff] at *;omega
  rw [←SourceSchedule.actual_size high,split_size q.p big]
  change (64^q.a*64^q.a)*((2*q.b)*4)*2^q.a=64^(2*q.a)*(2*(q.b*4*2^q.a))
  rw [two_mul q.a,pow_add];ring
theorem record_log(q:Layout)(δ:ℕ)(big:SourceSchedule.cutoff δ≤lam q.p):Nat.clog 2 q.variables_=lam q.p:=by
  rw [←level_]
  apply SourceSchedule.original_size
  rw [level_,←real_mass q δ big];exact balance q
theorem scale_(q:Layout):q.scale.log2=lam q.p:=Nat.log2_two_pow
theorem measure:Num src scale:=by
  let clock:=clock_.reindex Layout.p;let n:=old_size.reindex Layout.p;let h:=occurrences.reindex Layout.p
  let cap:=Capped.totalize (mul (const src 128) (plus (plus n.computes (mul (const src 2) h.computes)) (const src 2)))
  exact power_from src (fun q=>lam q.p) _ (fun q=>(PermissionUniversalSchedule.sizes (s0 q.p) (length_ q.p)).2.2.le) clock cap

theorem active_widths(q:Layout)(δ:ℕ)(big:SourceSchedule.cutoff δ≤lam q.p):
    6≤q.scale.log2 ∧ NativePrinted.leafThreshold q.scale q.scale.log2<q.M ∧
    NativePrinted.levels q.scale.log2 0≤q.M ∧ q.M≤q.scale*q.scale/2:=by
  have hi:131072≤lam q.p:=le_trans (Nat.le_max_left _ _) big
  have l:6≤lam q.p:=by omega
  let k:=lam q.p;let p:=2^(k-2)
  have positive:1≤p:=Nat.two_pow_pos _
  have full:q.scale=4*p:=by
    change 2^k=4*2^(k-2)
    calc
      2^k=2^(k-2+2):=congrArg (fun n:ℕ=>2^n) (by omega)
      _=4*2^(k-2):=by rw [pow_add]; exact Nat.mul_comm _ _
  have width_:q.M=3*p:=real_mass q δ big
  have root:2≤Nat.sqrt k:=Nat.le_sqrt.mpr (by omega)
  have nonzero:0<Nat.sqrt k:=by omega
  rw [scale_];refine ⟨l,?_,?_,?_⟩
  · change (q.scale+k.sqrt-1)/k.sqrt<q.M
    apply (Nat.div_lt_iff_lt_mul nonzero).mpr
    have mul_:=Nat.mul_le_mul_left (q.M-1) root
    have add:q.M*k.sqrt=(q.M-1)*k.sqrt+k.sqrt:=by rw [←Nat.succ_mul];congr 1;omega
    omega
  · change k/(131072*2^0)≤q.M
    have b:k-2<2^(k-2):=Nat.lt_two_pow_self
    have div_:k/(131072*2^0)≤k:=Nat.div_le_self _ _
    change k-2<p at b;omega
  · apply (Nat.le_div_iff_mul_le (by decide:0<2)).mpr
    have mul_:=Nat.mul_le_mul_left q.scale (show 2≤q.scale by omega)
    omega

set_option exponentiation.threshold 1100 in
theorem degree_bound(q:Layout)(δ:ℕ)(big:minimum δ≤lam q.p):δ≤Packing.degree q.scale 1:=by
  let t:=Nat.clog 2 (δ+1);let r:=Packing.ratioRound q.scale 1
  have h:1000*t≤lam q.p:=(Nat.le_max_right _ _).trans big
  have fit:δ≤2^t:=(Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _)
  have fixed:= (Packing.rounded_ratio q.scale 1 r (by decide)).mp (le_refl r)
  rw [Nat.mul_one] at fixed
  by_contra bad
  have lt_:r<δ:=(Nat.le_max_right 1 r).trans_lt (lt_of_not_ge bad)
  have up:r^1000≤(2^t)^1000:=Nat.pow_le_pow_left (lt_.le.trans fit) _
  rw [←pow_mul,Nat.mul_comm t 1000] at up
  have lim:2^(1000*t)≤q.scale:=Nat.pow_le_pow_right (by decide) h
  have zero:q.scale>0:=Nat.two_pow_pos _
  have more:2≤2^1000:=Nat.le_self_pow (by decide) _
  have twice:=Nat.mul_le_mul_right q.scale more
  omega
end Paper7.OrdinaryMenuPublic.LiteralFiles.Layout
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.record_log
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.active_widths
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.degree_bound
