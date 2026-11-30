import Paper7.AlgebraPermissionMixedPrecision
import Paper7.AlgebraTwoReadouts

/-! The same large-N choice of marked switches, representative copies,
orientation and owning cuts prices every mixed family of legal receivers. -/
namespace Paper7.PermissionMixedPrinted
open Finset CopyCuts TwoPrinted TwoLayouts RouteBias WordRestriction PermissionMixedModels PermissionMixedSource
open Filter
open scoped Classical BigOperators Topology
variable {N K k v:ℕ} {Q:Type}

def Prices (C:Q→Port N K→Bool) (m:Q→ℕ) (k:ℕ) (root:Fin N):Prop:=
  ∀{J L R H:Type} [Fintype J] [Field L] [CommRing R] [Field H]
    (q:J→Q) (b n:J→ℕ) (O W D:J→Type) [∀j,CommRing (O j)] [∀j,Field (D j)]
    (red:∀j,O j→W j) (emb:∀j,O j→+*D j) (join:∀j,D j→+*L)
    (obs:∀j,ReceiverPhysical.Side C (q j) true→(ReceiverPhysical.Side C (q j) false×Fin (b j))→W j)
    (_:∀j,Represents (red j) (emb j) (obs j) (n j)) (weight:∀j,Fin (b j)→L),
    ∃M:Data (C:=C) q b O,(∀j x y,red j (M j x y)=obs j x y) ∧
    ∀(φ:R→+*L) (ψ:R→+*H) (_:Function.Injective φ) (out:(Port N K→Bool)→R)
      (_:∀x,φ (out x)=line q b O D emb join weight M x),
      (((2:H)=0)→(∀x,ψ (out x)=(countCNF root x:H))→1≤∑j,(n j:ℚ)/2^m (q j)) ∧
      ((∀x,countCNF root x≤1→ψ (out x)=(countCNF root x:H))→(k.choose (k/2):ℚ)/2^k≤∑j,(n j:ℚ)/2^m (q j))

variable {A:Type} [Fintype A] [DecidableEq A] [Nonempty A]
local instance (N:ℕ):Nonempty (Fin (PhysicalCells.printedK N)):=Fin.pos_iff_nonempty.mp (PrintedWidths.positive_copies N)

theorem printed (many:22≤Fintype.card A):∀ᶠ N:ℕ in atTop,
    ∀(u v:ℕ) (root:Fin N) (seed:Pins N→Bool) (g:Layouts u v A root seed),MainLoad g→
    ∀Δ,2*(cellCount v)^2*Δ≤wires root seed→Collision g Δ→
    ∃z:Choice (TwoPrinted.fit N) (mainOwner g) (appendixOwner g) (gap N),
      (∀q:Coordinates u v,N≤30720000*gap N q*(RouteBias.width q).sqrt) ∧
      (∀signs,models root (assignment (SixPorts.source (TwoPrinted.fit N) z.labels z.copies) signs)=
        ∏i,((signs i false).toNat+(signs i true).toNat)) ∧ Prices (TwoReadouts.cuts g z) (gap N) (N/6) root:=by
  filter_upwards [PrintedWidths.eventual] with N ready
  intro u v root seed g main Δ room coll
  obtain ⟨⟨z⟩,margins⟩:=TwoPrinted.source g ready main many Δ room coll
  have large:2≤N:=by have:=ready.2.1;omega
  refine ⟨z,margins,TwoPrinted.restricted_models g z large,?_⟩
  intro J L R H _ _ _ _ q b n O W D _ _ red emb join obs models weight
  exact PermissionMixedSource.original q b n O W D red emb join obs models weight
    (SixPorts.source (TwoPrinted.fit N) z.labels z.copies) (fun i=>(z.copies i).2) (gap N)
    (fun _=>Nat.div_le_self ..) z.margin root large

#print axioms printed
end Paper7.PermissionMixedPrinted
