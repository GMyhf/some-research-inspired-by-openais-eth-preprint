import NativeModeNativeGroup

set_option autoImplicit false
namespace SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
open Paper7 NativeDfsControl.Files
open Menu (Slot Wires wirePairs sAt)
open NativeBlockGroup (Group contents code good tail)
open NativePortFilter (LeftPair)

theorem restriction_physical (m : Mode) (side : Bool) (g : Fin m.a.J)
    (i : Fin (m.more side g+1)) (x : Wires m.a m.d→Bool) :
    restrictPorts
      (portIds (fun e : Wires m.a m.d=>endpoint side ((wirePairs m.a m.d).get e)) g)
      (fun e : Wires m.a m.d=>endpoint (!side) ((wirePairs m.a m.d).get e))
      (endpoint (!side) (m.slot side g i))
      (m.groupWord side g x) = some ((m.decoder (m.slot side g i) x).port.out) := by
  let b := (m.decoder (m.slot side g i) x).port
  have hh := m.slot_home side g i
  cases side with
  | false =>
    change restrictPorts (portIds b.l g) b.r b.h
      (NativeDfsNetwork.PortWords.word b.l g x) = some b.out
    have eq : b.g=g := hh
    rw [← eq,native_sourceBits]
    exact restrict_source_left b.l b.r b.g b.h x
  | true =>
    change restrictPorts (portIds b.r g) b.l b.g
      (NativeDfsNetwork.PortWords.word b.r g x) = some b.out
    have eq : b.h=g := hh
    rw [← eq,native_sourceBits]
    exact restrict_source_right b.l b.r b.g b.h x

theorem decoder_port_independent (m : Mode) (side : Bool) (g : Fin m.a.J)
    (i : Fin (m.more side g+1)) (x y : Wires m.a m.d→Bool)
    (h : m.groupWord side g x=m.groupWord side g y) :
    (m.decoder (m.slot side g i) x).port.out =
      (m.decoder (m.slot side g i) y).port.out := by
  have u := restriction_physical m side g i x
  rw [h,restriction_physical m side g i y] at u
  exact (Option.some.inj u).symm

private theorem block_same (N d : Nat) (u v : List Bool) (ld : d≤N)
    (lu : u.length=Nat.clog 2 (N.choose d)) (lv : v.length=Nat.clog 2 (N.choose d))
    (h : u=v) :
    NativeBlockDecode.Job.mk N d u ld lu = NativeBlockDecode.Job.mk N d v ld lv := by
  cases h
  rfl

theorem code_local (m : Mode) (side : Bool) (g : Fin m.a.J)
    (i : Fin (m.more side g+1)) (x y : Wires m.a m.d→Bool)
    (h : m.groupWord side g x=m.groupWord side g y) :
    code (m.group side g x) i = code (m.group side g y) i := by
  have eq := decoder_port_independent m side g i x y h
  let q := m.slot side g i
  have b : (m.decoder q x).block=(m.decoder q y).block := by
    exact block_same (sAt m.a m.d q).b.Ngh (m.d q) _ _ (m.legal q)
      (m.decoder q x).width (m.decoder q y).width eq
  exact congrArg NativeBlockDecode.Job.answer b

theorem contents_local (m : Mode) (side : Bool) (g : Fin m.a.J)
    (x y : Wires m.a m.d→Bool)
    (h : m.groupWord side g x=m.groupWord side g y) (j : Nat) :
    contents (m.group side g x) j=contents (m.group side g y) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have cc : ∀ i : Fin (m.more side g+1),
        code (m.group side g x) i=code (m.group side g y) i :=
      fun i=>code_local m side g i x y h
    simp only [contents,ih]
    change (if p : j<m.more side g+1 then _ else _) =
      (if p : j<m.more side g+1 then _ else _)
    by_cases p : j<m.more side g+1
    · simp only [dif_pos p]
      let i : Fin (m.more side g+1) := ⟨j,p⟩
      have C := cc i
      have G : good (m.group side g x) i=good (m.group side g y) i :=
        congrArg (fun w=>w.headD false) C
      have T : tail (m.group side g x) i=tail (m.group side g y) i := by
        unfold tail
        rw [C]
        rfl
      rw [G,T]
    · simp [p]

#print axioms restriction_physical
#print axioms decoder_port_independent
#print axioms code_local
#print axioms contents_local
end SharpETH.Compact.NativeBucket.Width.NativeModeMetadata




