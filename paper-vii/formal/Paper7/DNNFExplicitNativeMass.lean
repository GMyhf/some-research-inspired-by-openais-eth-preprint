import Paper7.DNNFExplicitNativeMenus

/-! The numbered seat mass is the paper's actual packet wire count
on the marked menu. This converts the integral child exponent to
the public source scale without identifying it with a literal count. -/
namespace Paper7.DNNF.Explicit.NativeLayout
open NativeNetwork NativePackets ModeLabels SelectedRows SourceSeats

theorem packed_wires (N:ℕ) [NeZero N] (R:Type) [CommRing R] (z:Variable N→Bool):
    NativePackets.wires (maskedPack N R z).P=PermissionUniversalSchedule.mass (layer N):=by
  let a:=short N+2
  have le_:15*a+4≤layer N:=by
    have b:48*span N≤layer N-2:=(PermissionUniversalLinearSize.powers (sites N) (2*wires N)).2.2
    change 15*(short N+2)+4≤layer N
    rw [meshes];have:= (PermissionUniversalLinearSize.powers (sites N) (2*wires N)).1
    change 2≤span N at this;omega
  have t:=OrdinaryMenu.printed_wires (layer N) a le_ (by dsimp [a];omega)
  change NativePackets.wires (SourceSeats.full a (SourceSeats.pages a 64 (2*OrdinaryMenu.baselineQuarter a (batches N))))=_
  have eq:OrdinaryMenu.batches (layer N) a=batches N:=by rw [show a=span N from meshes N];rfl
  rw [←eq];exact t

theorem marked_child (N:ℕ) [NeZero N] (R:Type) [CommRing R] (z:Variable N→Bool) {depth:ℕ}
    (d:Fin (short N+2)) (t:FinitePrecision.Word (short N+2+1)) (ζ:R)
    (φ:TruncatedProbeMenu.Base→+*R) (active:Active d.val t)
    (β:Address (symbols (r:=64) (b:=pages N) d) d.val depth) (g:Fin 64):
    (2:R)^(PermissionUniversalSchedule.mass (layer N)/1024)∣contraction (SelectedRecurrence.childNet
      (symbols d) d.isLt t ζ (maskedPack N R z) (hiddenGroups N R z d) β g):=by
  have q:=first_divisor N R z d t ζ φ active β g
  rw [packed_wires] at q;exact q

end Paper7.DNNF.Explicit.NativeLayout
#print axioms Paper7.DNNF.Explicit.NativeLayout.marked_child
