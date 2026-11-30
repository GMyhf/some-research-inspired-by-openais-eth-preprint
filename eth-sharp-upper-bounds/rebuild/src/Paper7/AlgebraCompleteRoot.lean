import Paper7.AlgebraSourceCap

/-! The actual sign-independent full placement, including all group
capacities, as a frozen original root of the recursive source
simulation. A nonadaptive complete-probe high-bit decoder recovers
its contraction on the original declared order. -/

namespace Paper7.SourceSeats

open NativeNetwork NativePackets NativeShadow NativeMesh ModeLabels ProbeAccess

variable {a b u:ℕ} {S A R I:Type} [CommRing S] [CommRing A] [CommRing R] [Algebra ℚ R] [Fintype I]
  [Algebra TruncatedProbeMenu.Base A]
variable (N:Net A) (E:Seat a 64 b ≃ N.E) (row:N.V→Word a 64) (col:N.W→Word a 64)
  (lab:∀z:Seat a 64 b,(row (N.left (E z)),col (N.right (E z)))=cell z)
  (ha:0<a) (hu:0<u) (ua:u≤a) (um:u≤wires (pack N E).P)
  (nodes:Points a u→Fin (wires (pack N E).P*(2^(a+1)-1)+1)→S) (sep:∀t,NativeProbes.Separated (nodes t))

noncomputable def root : Frozen S N where
  a:=a
  B:=pages a 64 b
  u:=u
  ha:=ha
  hu:=hu
  hu_le:=ua
  F:=pack N E
  positive:=hu.trans_le um
  u_wires:=um
  views t:=owners N E row col lab ⟨_,t.property.2.trans_le ua⟩
  symbols t:=SourceSeats.symbols ⟨_,t.property.2.trans_le ua⟩
  printed t:=SourceSeats.printed ⟨_,t.property.2.trans_le ua⟩
  padding t:=space N E row col lab ⟨_,t.property.2.trans_le ua⟩
  probes:=nodes
  separated:=sep

variable (D:Order S A R) (bs:Module.Basis I TruncatedProbeMenu.Base A)

theorem high_probes (mark:∀q:Cell a 64,∀j:Fin b,∀s:Bool,Positive N (E ((q,(j,0)),extreme a s)))
    (p h:ℕ) (hsmall:h≤64^a*64^a*b)
    (fit:∀t:Points a u,h≤p+NativeBudget.extra (wires (pack N E).P) t+1) :
    let G:=root N E row col lab ha hu ua um nodes sep
    NativeCongruence.Close D.embed (p+1)
      (recover bs D G p h (asked bs D G p h)) (D.embed (contraction N)) := by
  let G:=root N E row col lab ha hu ua um nodes sep
  apply recovered bs D G p h fit
  intro t j
  apply dvd_trans (pow_dvd_pow _ hsmall)
  exact chart_word N E row col lab mark (D.coeff.comp D.base) _ t (t.property.2.trans_le ua) (D.coeff (nodes t j))

#print axioms root
#print axioms high_probes
end Paper7.SourceSeats
