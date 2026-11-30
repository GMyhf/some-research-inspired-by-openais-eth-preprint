import Paper7.OrdinaryMenuActiveLiteralPorts
import Paper7.OrdinaryMenuSmallLinearProbe
import Paper7.OrdinaryMenuSmallBoundaryProbe

/-! Put each small active original formula into its two finite semantic
source domains, using only its literal incidence in the checked root.
The fixed variable occurrence promise is unchanged. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot
open NativeDfsNetwork.PacketPorts CNFCloning
open scoped Classical

def active_sources {δ b:ℕ} (p:Formula) (small:lam p<b) (occ:∀i,Fintype.card (Fiber p.F i)≤δ)
    (s:ActiveSite) (scale:s.scale=2^lam p) (root:s.delta=1)
    (t:NativeMesh.Points (ar p) (lam p/131072))
    (seat:Fin (M0 p)↪Fin s.E) (vertex:Fin (s0 p)→Fin s.V)
    (ends:∀i,s.x (seat i)=vertex (left p i)):Linear.Sources δ b×Positive.Sources δ b:=
  let pos:=Actual.positive p t
  let fits:=Actual.checked_site p s scale root t seat vertex ends
  (⟨⟨p,small⟩,⟨pos,fits.1,occ⟩⟩,⟨⟨p,small⟩,⟨pos,fits.2,occ⟩⟩)

theorem active_names {δ b:ℕ} (p:Formula) (small:lam p<b) (occ:∀i,Fintype.card (Fiber p.F i)≤δ)
    (s:ActiveSite) (scale:s.scale=2^lam p) (root:s.delta=1)
    (t:NativeMesh.Points (ar p) (lam p/131072))
    (seat:Fin (M0 p)↪Fin s.E) (vertex:Fin (s0 p)→Fin s.V)
    (ends:∀i,s.x (seat i)=vertex (left p i)):
    let both:=active_sources p small occ s scale root t seat vertex ends
    Linear.name both.1=p ∧ Positive.name both.2=p:=⟨rfl,rfl⟩

#print axioms active_sources
#print axioms active_names
end Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot
