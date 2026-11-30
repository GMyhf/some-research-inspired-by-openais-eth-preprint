import Paper7.AlgebraCopyCuts
import Paper7.AlgebraPinOwners

/-! Whole original-source endpoint theorem. Arbitrary scalar factors
on the physical permission copies, and an integral terminal correct
in parity on all original inputs, imply the exponential entrance
bound. No matching, chosen split or target matrix rank is assumed. -/

namespace Paper7.CopyCuts
open HCSwitch HCPermissions OrdinaryPermissions MixedDraw AnalysisSplit SwitchRank SeparatedRank
open scoped Classical BigOperators

variable {Q T R K F:Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype T]
  [CommRing R] [Field K] [Field F] {N K₀:ℕ}
abbrev Port (N K₀:ℕ):=Edge N×Fin K₀

structure Term (c:Q→Port N K₀→Bool) (K:Type) where
  atCut:Q
  scale:K
  yes:({p:Port N K₀ // c atCut p=true}→Bool)→K
  no:({p:Port N K₀ // c atCut p=false}→Bool)→K

def work (c:Q→Port N K₀→Bool) (t:Term c K) (x:Port N K₀→Bool) :=
  t.scale*t.yes (fun p=>x p.val)*t.no (fun p=>x p.val)

def expand (ρ:Edge N→Fin K₀) (a:Arc (Fin N)→Bool) (p:Port N K₀) :=
  if p.2=ρ p.1 then a p.1.val else true

def sideInput (c:Q→Port N K₀→Bool) (ρ:Edge N→Fin K₀) (q:Q) (s:Bool)
    (x:{e:Arc (Fin N) //color (fun q e j=>c q (e,j)) ρ q e=s}→Bool) (p:{p:Port N K₀ // c q p=s}) :=
  if h:p.val.2=ρ p.val.1 then x ⟨p.val.1.val,(on_edge _ ρ q _).trans ((congrArg (fun j=>c q (p.val.1,j)) h).symm.trans p.property)⟩ else true

def compress (c:Q→Port N K₀→Bool) (ρ:Edge N→Fin K₀) (t:Term c K) :
    ArcFactors.Term (color (fun q e j=>c q (e,j)) ρ) K where
  coordinate:=t.atCut
  coeff:=t.scale
  onCut x:=t.yes (sideInput c ρ t.atCut true x)
  offCut x:=t.no (sideInput c ρ t.atCut false x)

omit [Fintype Q] [DecidableEq Q] [Nonempty Q] in
theorem compressed (c:Q→Port N K₀→Bool) (ρ:Edge N→Fin K₀) (a:Arc (Fin N)→Bool) (t:Term c K) :
    ArcFactors.value _ (compress c ρ t) a=work c t (expand ρ a) := by
  unfold ArcFactors.value work
  apply congrArg₂ (fun u v=>t.scale*t.yes u*t.no v) <;> funext p <;> simp [sideInput,expand]

/-- Positive-cube ordinary output, fixed rigid CNF topology. -/
noncomputable def countCNF (root:Fin N) (x:Port N K₀→Bool) :=
  Fintype.card (model (immutable (loopless N) root (bits (fun _=>true) (fun e j=>x (e,j)))))

theorem frontier [Nonempty (Fin K₀)] (root:Fin N) (c:Q→Port N K₀→Bool)
    (lo:∀q,(Fintype.card (Edge N):ℚ)*K₀/10≤SourceSampling.population (fun q e j=>c q (e,j)) q)
    (hi:∀q,SourceSampling.population (fun q e j=>c q (e,j)) q≤9*Fintype.card (Edge N)*K₀/10)
    (copyRoom:100*Fintype.card Q≤N*(N-1))
    (k d:ℕ) (blocks:1000*(4*k+2)≤N)
    (width:2*d*Fintype.card Q+Nat.clog 2 (Fintype.card Q)≤k/16384)
    (rounding:Fintype.card Q*k≤d^2)
    (φ:R→+*K) (ψ:R→+*F) (inj:Function.Injective φ) (two:(2:F)=0)
    (O:(Port N K₀→Bool)→R) (parity:∀x,ψ (O x)=(countCNF root x:F))
    (terms:T→Term c K) (sum:∀x,φ (O x)=∑t,work c (terms t) x) :
    2^d≤Fintype.card T := by
  haveI : Nonempty (Fin N):=⟨root⟩
  obtain ⟨ρ,bal⟩:=balanced (fun q e j=>c q (e,j)) lo hi copyRoom
  let C:=color (fun q e j=>c q (e,j)) ρ
  obtain ⟨fit,σ,pick,actual,cuts⟩:=common_source root (by omega) ρ C k bal blocks
  let S:=ring fit σ
  let X:=ArcFactors.owner S pick C false
  let Y:=ArcFactors.owner S pick C true
  have lower (q:Q):(2:ℚ)*d*Fintype.card Q≤crossings X Y q := by
    have hc:k/16384≤crossings X Y q+Nat.clog 2 (Fintype.card Q):=cuts q
    exact_mod_cast (show 2*d*Fintype.card Q≤crossings X Y q by omega)
  obtain ⟨δ,price⟩:=signed_price (R:=R) (K:=K) (F:=F) (T:=T) X Y d lower (by rw [Fintype.card_fin];exact_mod_cast rounding)
  let input:=fun x y:Fin k→Bool=>expand ρ (ArcFactors.input S pick δ x y)
  let W:Matrix (Fin k→Bool) (Fin k→Bool) R:=fun x y=>O (input x y)
  let H:=fun t=>ArcFactors.restrictTerm S pick C δ (compress c ρ (terms t))
  apply price φ ψ inj two W _ H (fun t=>(terms t).atCut) _ (fun _=>rfl) (fun _=>rfl)
  · intro x y
    apply (parity (input x y)).trans
    exact congrArg (fun m:ℕ=>(m:F)) (actual (signs δ x y))
  · ext x y
    change φ (O (input x y))=_
    rw [Matrix.sum_apply,sum]
    apply Finset.sum_congr rfl
    intro t _
    exact ((ArcFactors.restricted S pick C δ x y (compress c ρ (terms t))).trans (compressed c ρ _ _)).symm

#print axioms compressed
#print axioms frontier
end Paper7.CopyCuts
