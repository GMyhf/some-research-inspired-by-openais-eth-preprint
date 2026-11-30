import Paper7.AlgebraPermissionHeavyFactors

/-! A single arbitrary joint-state response, or a single modular word
decoder, may aggregate genuine products from different coordinates of the
selected route. Its rank is charged on this adaptive physical split. -/
namespace Paper7.PermissionHeavyReadouts

open Finset CopyCuts HeavyWords PermissionBundleFrame PermissionProbeTranscript PermissionHeavyRoute
  PermissionGlobalResponse
open scoped Classical BigOperators

variable {N k K u s m:ℕ} {A O:Type} [Fintype A] [DecidableEq A]
  {P:Program (Edge N) K O} {hist:Frame (Edge N) K×O} {root:Fin N}
  {word:Port N K→Word u A} {a b:Word u A} (w:Witness (k:=k) P hist root word a b)
  (coord:Fin s→Fin (u+1))

open PermissionHeavyFactors
variable {L R F:Type} [Field L] [CommRing R] [Field F]
  (c:Fin m→L) (row:Fin m→Fin s→L) (f:(Fin m→L)→L) (inputs:Factors word coord L)

noncomputable def degree := (PermissionJointStates.image c row
  (fun x y=>PermissionDegree.entrances word coord inputs (setting w x y))).card-1

theorem field (φ:R→+*L) (ψ:R→+*F) (inj:Function.Injective φ) (out:(Port N K→Bool)→R)
    (exact_:∀x y,φ (out (setting w x y))=f (PermissionJointStates.observe c row
      (PermissionDegree.entrances word coord inputs (setting w x y)))) :
    let d:=degree w coord c row inputs
    ((2:F)=0 → Parity w (ψ ∘ out) → 2^k≤(s+d).choose d) ∧
      (Promised w (ψ ∘ out) → k.choose (k/2)≤(s+d).choose d) := by
  obtain ⟨poly,deg,match_⟩:=PermissionJointStates.actual c row
    (fun x y=>PermissionDegree.entrances word coord inputs (setting w x y)) f
  obtain ⟨l,r,fact⟩:=realized w coord inputs
  let M:Matrix (PermissionDegree.Side k) (PermissionDegree.Side k) R:=fun x y=>out (setting w x y)
  have eq:φ.mapMatrix M=PermissionDegree.matrix poly l r:=by
    ext x y
    change φ (out (setting w x y))=_
    exact ((exact_ x y).trans (match_ x y).symm).trans (congrArg (fun z=>MvPolynomial.eval z poly) (funext (fact x y)))
  apply transfer w φ ψ inj M _ (ψ ∘ out) (fun _ _=>rfl)
  rw [eq]
  exact PermissionDegree.rank poly l r deg

variable (width prec:ℕ) (decode:ZMod (2^(width+1))→ZMod (2^(prec+1))) (ints:Factors word coord ℤ)

theorem modular :
    let d:=PermissionModularWord.cutoff width (prec+1)
    let out:=PermissionGlobalResponse.bit word coord width prec decode ints
    (Parity w out → 2^k≤(s+d).choose d) ∧ (Promised w out → k.choose (k/2)≤(s+d).choose d) := by
  obtain ⟨l,r,fact⟩:=realized w coord ints
  let I:=PermissionModularWord.Index s width (prec+1)
  let B:Matrix (PermissionDegree.Side k) I ℤ:=fun x i=>PermissionModularWord.sender width (prec+1) l i x
  let V:Matrix I (PermissionDegree.Side k) ℤ:=fun i y=>PermissionModularWord.receiver width (prec+1) decode r i y
  let M:=B*V
  let φ:=Int.castRingHom ℚ
  let ψ:=Int.castRingHom (ZMod 2)
  let out:=PermissionGlobalResponse.bit word coord width prec decode ints
  have res (x y:PermissionDegree.Side k):ψ (M x y)=out (setting w x y):=by
    have h:=PermissionModularWord.separated width (prec+1) decode l r (Nat.succ_pos _) x y
    have residue:=congrArg (PermissionGlobalResponse.reduce prec) h
    rw [map_intCast] at residue
    change _=PermissionGlobalResponse.reduce prec (decode (∑j,((PermissionDegree.entrances word coord ints (setting w x y) j:ℤ):ZMod _)))
    simp_rw [fact,Int.cast_mul]
    exact residue
  have rank : (φ.mapMatrix M).rank≤(s+PermissionModularWord.cutoff width (prec+1)).choose (PermissionModularWord.cutoff width (prec+1)):=by
    have shape:φ.mapMatrix M=B.map φ*V.map φ:=by
      ext x y
      change φ (∑i,B x i*V i y)=∑i,φ (B x i)*φ (V i y)
      simp only [map_sum,map_mul]
    rw [shape]
    exact ((Matrix.rank_mul_le_left ..).trans (B.map φ).rank_le_card_width).trans (PermissionModularWord.size ..)
  have h:=transfer w φ ψ Int.cast_injective M rank out res
  exact ⟨h.1 (by decide),h.2⟩

#print axioms field
#print axioms modular
end Paper7.PermissionHeavyReadouts
