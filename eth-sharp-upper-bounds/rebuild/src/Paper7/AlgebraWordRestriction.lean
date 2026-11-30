import Paper7.AlgebraHeavyWords
import Paper7.AlgebraSixSelect

/-! A fixed split for all coordinates of one full-word source layout,
on the original fixed occurrence-cloned Hamiltonian permission family. -/

namespace Paper7.WordRestriction
open Equiv Finset HeavyWords SixSelect SixSwitch HCPermissions OrdinaryPermissions
open scoped Classical BigOperators
variable {N k K u:ℕ} {A:Type} [AddCommGroup A] [Fintype A] [DecidableEq A]

structure Source (N k K u:ℕ) (A:Type) where
  fit:6*k≤N
  labels:Equiv.Perm (Fin N)
  representative:SixSelect.Edge N→Fin K
  live:Fin k×Bool ↪ SixSelect.Edge N
  location:∀b β,(live (b,β)).val=(v (ring fit labels) b (tail β).castSucc,v (ring fit labels) b (head β))
  words:Bool→Word u A
  separated:∀i,words false i≠words true i

noncomputable def assignment (s:Source N k K u A) (sign:Fin k→Bool→Bool) (p:CopyCuts.Port N K):Bool:=
  if p.2=s.representative p.1 then decide (enabled (ring s.fit s.labels) sign p.1.val.1 p.1.val.2) else true

omit [AddCommGroup A] [Fintype A] [DecidableEq A] in
theorem count (s:Source N k K u A) (root:Fin N) (hN:2≤N) (sign:Fin k→Bool→Bool):
    CopyCuts.countCNF root (assignment s sign)=∏b,((sign b false).toNat+(sign b true).toNat):=
  SixSwitch.ordinary s.representative root hN _ s.labels sign

theorem common [Nonempty (Fin K)] (word:CopyCuts.Port N K→Word u A) (C:ℕ)
    (cap:∀w,Fintype.card A^(u+1)*SourceUnions.size word w≤C*Fintype.card (CopyCuts.Port N K))
    (orbit:4*C<3*Fintype.card A) (room:128*Fintype.card A^(u+1)≤N):
    ∃s:Source N (N/(128*Fintype.card A^(u+1))) K u A,∀p,
      word (s.live p,s.representative (s.live p))=s.words p.2:=by
  classical
  let S:=Fintype.card A^(u+1)
  have pos:0<S:=pow_pos Fintype.card_pos _
  have nlarge:2≤N:=by change 128*S≤N at room;omega
  have arcPos:0<Fintype.card (SixSelect.Edge N):=by rw [CopyCuts.edge_card];exact Nat.mul_pos (by omega) (by omega)
  letI:=Fintype.card_pos_iff.mp arcPos
  obtain ⟨w,z,diff,hw,hz⟩:=heavy_arcs word C cap orbit
  rw [CopyCuts.edge_card] at hw hz
  obtain ⟨L⟩:=dense_layout S pos room (arcSet word w) (arcSet word z) hw hz
  let k:=N/(128*S)
  have fit:6*k≤N:=by
    have h:=Fintype.card_le_of_embedding L.port
    simpa only [Fintype.card_prod,Fintype.card_fin,Nat.mul_comm,k] using h
  let σ:=realization fit L.port
  let words (β:Bool):Word u A:=if β then z else w
  have supplied (b:Fin k) (β:Bool):∃e∈arcSet word (words β),e.val=(L.port (b,(tail β).castSucc),L.port (b,head β)):=by
    cases β
    · exact L.red b
    · exact L.blue b
  let live (p:Fin k×Bool):SixSelect.Edge N:=(supplied p.1 p.2).choose
  have loc(p:Fin k×Bool):(live p).val=(L.port (p.1,(tail p.2).castSucc),L.port (p.1,head p.2)):=(supplied _ _).choose_spec.2
  have inj:Function.Injective live:=by
    intro p q e
    have E:=(loc p).symm.trans ((congrArg Subtype.val e).trans (loc q))
    have tailEq:=L.port.injective (congrArg Prod.fst E)
    exact Prod.ext (congrArg (fun y:Fin k×Fin 6=>y.1) tailEq) ((by decide:Function.Injective fun β=>(tail β).castSucc) (congrArg (fun y:Fin k×Fin 6=>y.2) tailEq))
  have copy(p:Fin k×Bool):∃j,word (live p,j)=words p.2:=(mem_arcSet word _ _).mp (supplied p.1 p.2).choose_spec.1
  let index(p:Fin k×Bool):Fin K:=(copy p).choose
  let rep:=Function.extend live index (fun _=>Classical.arbitrary (Fin K))
  let source:Source N k K u A:=
    {fit:=fit,labels:=σ,representative:=rep,live:=⟨live,inj⟩,
     location:=fun b β=>by change (live (b,β)).val=_;rw [loc,realizes,realizes]
     words:=words,separated:=diff}
  refine ⟨source,fun p=>?_⟩
  change word (live p,rep (live p))=words p.2
  rw [show rep (live p)=index p from inj.extend_apply ..];exact (copy p).choose_spec

#print axioms count
#print axioms common
end Paper7.WordRestriction
