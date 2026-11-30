import Paper7.AlgebraPermissionMenuCovariance

/-! Native symbol cuts for every member of a finite menu on the same
physical survivor population. Each layout uses its own alphabet and width. -/
namespace Paper7.PermissionMenuWords

open Finset MainAverage PairBias SourceUnions HeavyWords
open scoped Classical BigOperators

variable {G E : Type} [Fintype G] [Nonempty G] [Fintype E]
  {A : G→Type} [∀ g,Fintype (A g)] [∀ g,DecidableEq (A g)] [∀ g,Nonempty (A g)]
  (u:G→ℕ) (word:(g:G)→E→Word (u g) (A g))

def cut (U:(g:G)→Fin (u g+1)→Finset (A g)) (i:(g:G)×Fin (u g+1)) (p:E) : Bool :=
  RouteBias.color (word i.1) (U i.1) i.2 p

theorem common (S:Finset E) [Nonempty S] (large:99*Fintype.card E≤100*S.card)
    (c:G→ℕ) (small:∀g,c g≤37)
    (cap:∀g w,Fintype.card (A g)^(u g+1)*size (word g) w≤c g*Fintype.card E)
    (many:∀g,1000*c g≤891*Fintype.card (A g)) :
    ∃ U:(g:G)→Fin (u g+1)→Finset (A g), ∃ b:S→ℚ, (∀p,|b p|≤1) ∧
      ∀i:(g:G)×Fin (u g+1),3*CommonBias.scale (u i.1+1)/(1600*Fintype.card G)≤
        |mean (fun p:S=>b p*PairBias.centered (fun z:S=>cut u word U i z.val) p)| := by
  choose U balance using fun g=>PermissionConditionalWords.limited S (word g) (c g) large (cap g) (many g)
  let grouped (g:G) (i:Fin (u g+1)) (a:A g) := decide (a∈U g i)
  have density (g:G) (w:Word (u g) (A g)) : Fintype.card (Fin (u g+1)→A g)*
      size (fun p:S=>word g p.val) w≤38*Fintype.card S := by
    simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using
      PermissionConditionalWords.joint_bound S (word g) large (cap g) (show 100*c g≤99*38 by have:=small g;omega) w
  obtain ⟨b,bb,h⟩ := PermissionMenuCovariance.menu (fun g=>u g+1) (fun g (p:S)=>word g p.val) grouped density balance
  exact ⟨U,b,bb,h⟩

#print axioms common
end Paper7.PermissionMenuWords
