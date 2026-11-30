import Paper7.NativeMersenneOriginalChoice
import Paper7.NativeMersenneMatchingLabels

/-! The same 64-group source recurrence at the original p_t-bit root.
The source address constructor is injective, the budget accepts every
tuple, and each of these actual complete group products is nonzero. -/
noncomputable section
namespace Paper7.NativeMersenne.Scale
open NativePhysicalSlots NativePackets NativeTiles FinitePrecision NativeCauchy ModeLabels SelectedRows SelectedPacket NativePacketSum SelectedRecurrence
open scoped BigOperators

def typedTable (s:ℕ):=Picked (symbols s)→AddressOf (Fin (2*k s)) (k s)

def numPicked (s:ℕ):Fin (chosen s)≃Picked (symbols s):=
  Fintype.equivOfCardEq ((Fintype.card_fin _).trans (counts s).1.symm)

def rawIndex (s:ℕ):typedTable s≃(Fin (chosen s)→AddressOf (Fin (2*k s)) (k s)):=
  (numPicked s).symm.arrowCongr (Equiv.refl _)

theorem printed_width (s p:ℕ):2*k s≤width s p-1 ∧ 0<width s p:=by
  have big:=fits s p;have ks:0<k s:=by have p: a s+2≤k s:=(scaled s).2.1;omega
  have ps:1≤chosen s:=by unfold chosen blocks;have q:=Nat.two_pow_pos (rootLog s-a s-6);omega
  have mul_:=Nat.mul_le_mul_right (k s^2) (show 2≤3*chosen s by omega)
  have sq:k s≤k s^2:=by rw [pow_two];simpa only [Nat.mul_one] using Nat.mul_le_mul_left (k s) ks
  omega

theorem side_room (s:ℕ):k s≤2^(a s)/2:=by
  have v:= (scaled s).2.2.2;change 2*k s≤2^a s at v;omega

theorem side_two (s:ℕ):2<2^a s:=by
  have q:=growth s;have e:(2:ℕ)^(a s)=64*sq s*(k s+1):=(scaled s).2.2.1
  have p:=Nat.mul_le_mul_left (64*sq s) (show 1≤k s+1 by omega);omega

theorem pos_a (s:ℕ):0<a s:=by unfold a u sq;positivity

def sourceValue (s p:ℕ) (β:typedTable s):Word (width s p):=
  let sym:=symbols s;let L:=(fullSheet (a s) (allPackets s)).tile sym 0
  ∏g,value L sym (pos_a s) (rootPoint (a s)) (1:Word (width s p))
    (inherited L (unaryRows (Word (width s p)) (a s) (k s) sym) (unaryCols (Word (width s p)) (a s) (k s) sym))
    (chosenAddress sym (printed_width s p).1 β) g

theorem source_eq (s p:ℕ) (β:typedTable s):
    sourceValue s p β=tableValue (Word (width s p)) (j s) (origin (a s)) (rootPoint (a s))
      (evenBank (chosen s) (j s) (a s)) (oddBank (chosen s) (a s)) (rawIndex s β):=by
  dsimp only [sourceValue];rw [original_pins,matched_values _ _ _ (side_two s) (side_room s)]
  exact (Equiv.prod_comp (numPicked s) (fun z:Picked (symbols s)=>packet (Word (width s p)) (origin (a s)) (rootPoint (a s))
    (fun i:Fin (k s)=>rowAnchor (a s) i.val) Fin.val (labelFor (β z)) (fun i:Fin (2^(a s)/2)=>otherColumn (a s) i.val))).symm

theorem admitted (s p:ℕ) (β:typedTable s):
    sourceValue s p β≠0 ∧ weight (symbols s) (chosenAddress (symbols s) (printed_width s p).1 β)<width s p ∧
    totalDegreeOf (actualChoice (a s) (pos_a s) (side_room s) (symbols s) (printed_width s p).1 β)≤wires (fullSheet (a s) (allPackets s)).layout:=by
  have nonzero:sourceValue s p β≠0:=by rw [source_eq];exact (same_scale s p).1 _
  refine ⟨nonzero,?_,choice_limit ..⟩
  by_contra! over
  let n:=width s p-1
  have eq_:n+1=width s p:=by have h:0<width s p:=(printed_width s p).2;dsimp only [n];omega
  have two:(2:Word (width s p))^(n+1)=0:=by rw [eq_];simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^width s p)
  let sh:=fullSheet (a s) (allPackets s);let L:=sh.tile (symbols s) 0
  exact nonzero (overflow L (symbols s) (pos_a s) (rootPoint (a s)) (1:Word (width s p))
    (sh.printed ..) (actual_chart _ (pos_a s)).2 two _ _ (eq_.symm ▸ over))

end Paper7.NativeMersenne.Scale
#print axioms Paper7.NativeMersenne.Scale.admitted
