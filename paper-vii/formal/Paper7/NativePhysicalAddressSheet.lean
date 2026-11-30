import Paper7.NativePhysicalPacketBounds

/-! There is one public exponent per original two-symbol crossing
mode. Its target group comes from the opposite printed orientation,
so none of the sixty-four replicated working slices is supplied. -/
namespace Paper7.NativePhysicalSlots
open NativePackets NativeTiles ModeLabels SelectedRows NativeOriginalSourceFactors
variable {a B d K:ℕ}

abbrev Pairs (a B:ℕ):=Fin B→Bool→Fin a→Fin 64
def symbols (pairs:Pairs a B) (d:Fin a):Symbols B 64:=fun p b=>pairs p b d

def exponent (s:Symbols B 64) (β:Address s d K) (p:Fin B) (r:Tile d) (k:Fin K):ℕ:=
  dense β p (dst s p r) r k

theorem original_exponent (s:Symbols B 64) (β:Address s d K) (p:Fin B) (g:Fin 64) (r:Tile d) (k:Fin K):
    dense β p g r k=if g=dst s p r then exponent s β p r k else 0:=by
  by_cases hg:g=dst s p r
  · subst g;rw [if_pos rfl];rfl
  · rw [if_neg hg,dense,dif_neg (fun yes=>hg yes.2.symm)]

theorem counted (s:Symbols B 64) (β:Address s d K) (p:Fin B) (r:Tile d) (k:Fin K):
    exponent s β p r k≤weight s β:=exponent_le s β p (dst s p r) r k

def physicalBits (P:Sheet a B) (s:Symbols B 64) (d:ℕ) (p:Fin B) (g:Fin 64)
    (Y X:Fin (2^a)→Bool):PBits (P.tile s d) p g:=
  (fun i=>Y (physical (rowMask P s d p g) i),fun u=>X (physical (tileMask P s d p g u.1) u.2))

theorem selected_bit (P:Sheet a B) (s:Symbols B 64) (d:ℕ) (p:Fin B) (g:Fin 64)
    (Y X:Fin (2^a)→Bool) (i:Fin (slots (colMask P s d p g)).length):
    (physicalBits P s d p g Y X).2 (P.order s d p g i)=X (physical (colMask P s d p g) i):=by
  let u:=P.order s d p g i
  have eq:=at_include (colMask P s d p g) (residue d) u
  have keep:includeSlot (colMask P s d p g) (residue d) u=i:=include_split ..
  rw [keep] at eq
  exact congrArg X eq.symm

end Paper7.NativePhysicalSlots
#print axioms Paper7.NativePhysicalSlots.original_exponent
#print axioms Paper7.NativePhysicalSlots.selected_bit
