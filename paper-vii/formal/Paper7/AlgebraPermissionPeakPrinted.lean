import Paper7.AlgebraPermissionPeakGeometry
import Paper7.AlgebraPermissionPeakGrowth

/-! Eventual peak lower bounds with the printed source, physical owning
cuts, actual word outputs and the charged polynomial record family bound.
Only agreement on the ordinary decision minor is required. -/
namespace Paper7.PermissionPeakPrinted
open Finset Filter CopyCuts TwoPrinted TwoLayouts RouteBias PermissionMixedModels PermissionMixedSource
open PermissionPeakBudget PermissionPeakGeometry PermissionPeakGrowth
open scoped Classical BigOperators Topology
variable {A:Type} [Fintype A] [DecidableEq A] [Nonempty A]
local instance (N:ℕ):Nonempty (Fin (PhysicalCells.printedK N)):=Fin.pos_iff_nonempty.mp (PrintedWidths.positive_copies N)

def divisor (f e H D β N:ℕ):=2*constant 368640000 (f+1) H (e+1) D*(Nat.clog 2 N)^(β+1)

def Large (f e H D β N:ℕ) {J:Type} (L:J→List ℕ):Prop:=
  ∃j,∃a∈L j,0<N/divisor f e H D β N ∧ N/divisor f e H D β N≤FinitePrecision.depthOfSchedule (L j) ∧
    2^(N/divisor f e H D β N)≤a+1

theorem polynomial (N e:ℕ) (n:ℕ) (hn:n≤N^e):n≤2^(e*Nat.clog 2 N):=
  hn.trans ((Nat.pow_le_pow_left (Nat.le_pow_clog (by decide:1<2) N) e).trans_eq (by rw [←pow_mul,Nat.mul_comm]))

/-- β=0 allows a fixed number of scalar messages per record, and β=1
allows logarithmically many coordinates. All other polynomial degrees are
fixed before the input size is quantified. -/
theorem physical (many:22≤Fintype.card A) (f e H D β:ℕ):∀ᶠ N:ℕ in atTop,
    ∀(u v:ℕ) (root:Fin N) (seed:Pins N→Bool) (g:Layouts u v A root seed),MainLoad g→
    ∀Δ,2*(cellCount v)^2*Δ≤wires root seed→Collision g Δ→
    ∃z:Choice (TwoPrinted.fit N) (mainOwner g) (appendixOwner g) (gap N),
    ∀{J L R H':Type} [Fintype J] [Field L] [CommRing R] [Field H']
      (q:J→Coordinates u v) (b n h p:J→ℕ) (caps:J→List ℕ) (O W K:J→Type) [∀j,CommRing (O j)] [∀j,Field (K j)]
      (red:∀j,O j→W j) (emb:∀j,O j→+*K j) (join:∀j,K j→+*L)
      (obs:∀j,ReceiverPhysical.Side (TwoReadouts.cuts g z) (q j) true→(ReceiverPhysical.Side (TwoReadouts.cuts g z) (q j) false×Fin (b j))→W j)
      (_:∀j,Represents (red j) (emb j) (obs j) (n j)) (weight:∀j,Fin (b j)→L),
      Fintype.card J≤N^f→(∀j,h j≤H*(Nat.clog 2 N)^β)→(∀j,p j≤N^e)→(∀j,(caps j).length≤D)→
      (∀j,Model (n j) (h j) (p j) (caps j) ((e+1)*Nat.clog 2 N))→
      ∃M:Data (C:=TwoReadouts.cuts g z) q b O,(∀j x y,red j (M j x y)=obs j x y) ∧
      ∀(φ:R→+*L) (ψ:R→+*H') (_:Function.Injective φ) (out:(Ports N→Bool)→R)
        (_:∀x,φ (out x)=line q b O K emb join weight M x),
        (∀x,countCNF root x≤1→ψ (out x)=(countCNF root x:H'))→Large f e H D β N caps:=by
  filter_upwards [PermissionMixedPrinted.printed many,PrintedWidths.eventual,
    eventual 368640000 (f+1) H (e+1) D β,MainSparse.clog_power_eventually H β] with N all_ ready force small
  intro u v root seed g main Δ room coll
  obtain ⟨z,margin,_,law⟩:=all_ u v root seed g main Δ room coll
  refine ⟨z,?_⟩
  intro J L R H' _ _ _ _ q b n h p caps O W K _ _ red emb join obs models weight records coords digits phases profile
  obtain ⟨M,correct,price⟩:=law (R:=R) (H:=H') q b n O W K red emb join obs models weight
  refine ⟨M,correct,?_⟩;intro φ ψ inj out row accurate
  have estimate:1/((N/6:ℕ)+1:ℚ)≤∑j,(n j:ℚ)/2^gap N (q j):=(middle _).trans ((price φ ψ inj out row).2 accurate)
  have large:2≤N:=by have:=ready.2.1;omega
  have card:((N/6)+1)*Fintype.card J≤2^((f+1)*Nat.clog 2 N):=by
    apply polynomial;rw [pow_succ'];exact Nat.mul_le_mul (by omega) records
  have en:N≤N^(e+1):=Nat.le_self_pow (by omega) _
  have raw:∀j,h j≤2^((e+1)*Nat.clog 2 N):=fun j=>polynomial N _ _ (((coords j).trans small).trans en)
  have prec:∀j,p j≤2^((e+1)*Nat.clog 2 N):=fun j=>polynomial N _ _ ((digits j).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ e)))
  exact force n (fun j=>gap N (q j)) h p caps (N/6) (minimum N u v) (bottleneck g main many Δ room coll ready margin)
    (fun j=>lower N (q j)) estimate card coords raw prec phases profile

#print axioms physical
end Paper7.PermissionPeakPrinted
