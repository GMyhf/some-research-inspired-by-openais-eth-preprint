import Paper7.AlgebraMenuGeometry
import Paper7.AlgebraProbeRecovery

/-! Word reduction of the physical forced-root theorem. Vertex tables
are mapped over the same real edge type. The power in the high-digit
decoder is proved from the actual prescribed unary rows of the host. -/

namespace Paper7.SourceSeats

open NativeNetwork NativePackets NativeShadow NativeMesh ModeLabels

variable {a r b u:ℕ} {A S:Type} [CommRing A] [CommRing S]
variable (N:Net A) (E:Seat a r b ≃ N.E)

def mapNet (φ:A→+*S) : Net S where
  E:=N.E
  V:=N.V
  W:=N.W
  eFinite:=N.eFinite
  vFinite:=N.vFinite
  wFinite:=N.wFinite
  left:=N.left
  right:=N.right
  lval v x:=φ (N.lval v x)
  rval w x:=φ (N.rval w x)
  llocal v x y h:=congrArg φ (N.llocal v x y h)
  rlocal w x y h:=congrArg φ (N.rlocal w x y h)

theorem positive_map (φ:A→+*S) {w:N.E} (h:Positive N w) : Positive (mapNet N φ) w := by
  intro x
  change φ (N.lval (N.left w) x)=_
  rw [h];split <;> simp

variable (row:N.V→Word a r) (col:N.W→Word a r)
variable (cells:∀z:Seat a r b,(row (N.left (E z)),col (N.right (E z)))=cell z)
variable (marks:∀q:Cell a r,∀j:Fin b,∀s:Bool,Positive N (E ((q,(j,0)),extreme a s)))

include cells marks in
theorem chart_word (κ:TruncatedProbeMenu.Base→+*A) (n:ℕ) (t:Points a u)
    (depth:NativePole.level (origin a) t.val<a) (z:A) :
    (2:NativeWords.Word A (n+1))^(r^a*r^a*b)∣
      NativeWords.reduce A (n+1) ((localPoly (pack N E) t).eval z) := by
  let π:=NativeWords.reduce A (n+1)
  let N':=mapNet N π
  let F':=pack N' E
  let d:Fin a:=⟨_,depth⟩
  have force (q:Cell a r) (j:Fin b) (s:Bool) : Positive N' (E ((q,(j,0)),extreme a s)) :=
    positive_map N π (marks q j s)
  have p:=probe_power N' E row col cells force (π.comp κ) d t.val (active t) (π z) (NativeWords.two_zero A (n+1))
  rw [local_eval,NativeDeformation.deformation_map]
  have left:π ∘ leftValue (pack N E)=leftValue F' := by funext x;apply map_prod
  have right:π ∘ rightValue (pack N E)=rightValue F' := by funext x;apply map_prod
  have weights_eq:(fun k i j=>π (weights (pack N E).P t.val z k i j))=weights F'.P t.val (π z) := by
    funext k i j;exact NativeReduction.kernel π κ _ _ _ _
  change _∣deformation F'.P (π ∘ leftValue (pack N E)) (π ∘ rightValue (pack N E)) _
  rw [left,right,weights_eq];exact p

variable {U V:Type} [Fintype U] [Fintype V] (own:U×Bool→V) (lr:V→Word a r) (lc:U→Word a r)
  (T:(v:V)→({e:U×Bool // own e=v}→Bool)→A) (ha:0<a)
  (small:∀v w,16*SourceHost.oldLoad own lr lc v w<height a b)

theorem original_word (κ:TruncatedProbeMenu.Base→+*A) (n:ℕ) (t:Points a u)
    (depth:NativePole.level (origin a) t.val<a) (z:A) :
    (2:NativeWords.Word A (n+1))^(r^a*r^a*b)∣NativeWords.reduce A (n+1)
      ((localPoly (pack _ (place own lr lc T ha small)) t).eval z) :=
  chart_word _ _ _ _ (place_cell own lr lc T ha small) (place_positive own lr lc T ha small) κ n t depth z

#print axioms chart_word
#print axioms original_word
end Paper7.SourceSeats
