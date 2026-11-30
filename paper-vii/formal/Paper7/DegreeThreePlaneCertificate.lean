import Paper7.DegreeThreePlaneGeometry

/-! Sound integer checks for actual real polygonal plane drawings.
A pair of bounding boxes is disjoint or their entire overlap is confined
to one shared endpoint. All checks use only measured integer coordinates. -/
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing
def apart (a b c d:Point):Prop:=
  (high a b).1<(low c d).1 ∨ (high c d).1<(low a b).1 ∨ (high a b).2<(low c d).2 ∨ (high c d).2<(low a b).2
instance (a b c d:Point):Decidable (apart a b c d):=by unfold apart;infer_instance
def fence (l r s u n:ℤ):Prop:=(n≤l ∨ n≤s) ∧ (r≤n ∨ u≤n)
instance (l r s u n:ℤ):Decidable (fence l r s u n):=by unfold fence;infer_instance
def pin (a b c d v:Point):Prop:=
  fence (low a b).1 (high a b).1 (low c d).1 (high c d).1 v.1 ∧
  fence (low a b).2 (high a b).2 (low c d).2 (high c d).2 v.2
instance (a b c d v:Point):Decidable (pin a b c d v):=by unfold pin;infer_instance

private theorem disjoint_ {a b c d:Point} {p:RealPoint} (h:apart a b c d) (ab:realBox a b p) (cd:realBox c d p):False:=by
  obtain ⟨l,r,dn,u⟩:=ab
  obtain ⟨l',r',dn',u'⟩:=cd
  rcases h with x|x|x|x
  · exact (not_lt_of_ge (by exact_mod_cast l'.trans r)) x
  · exact (not_lt_of_ge (by exact_mod_cast l.trans r')) x
  · exact (not_lt_of_ge (by exact_mod_cast dn'.trans u)) x
  · exact (not_lt_of_ge (by exact_mod_cast dn.trans u')) x

private theorem trapped {l r s u n:ℤ} (p:ℝ) (h:fence l r s u n)
    (hl:(l:ℝ)≤p) (hr:p≤r) (hs:(s:ℝ)≤p) (hu:p≤u):p=(n:ℝ):=by
  apply le_antisymm
  · rcases h.2 with h|h
    · exact hr.trans (by exact_mod_cast h)
    · exact hu.trans (by exact_mod_cast h)
  · rcases h.1 with h|h
    · exact le_trans (by exact_mod_cast h) hl
    · exact le_trans (by exact_mod_cast h) hs

theorem single {a b c d v:Point} {p:RealPoint} (h:pin a b c d v) (ab:realBox a b p) (cd:realBox c d p):p=real v:=
  Prod.ext (trapped p.1 h.1 ab.1 ab.2.1 cd.1 cd.2.1) (trapped p.2 h.2 ab.2.2.1 ab.2.2.2 cd.2.2.1 cd.2.2.2)

variable {V E:Type} (G:Graph V E) (n:E→ℕ) (pos:Node V n→Point)
def guard (i j:Arc n):Prop:=
  let s:=start G n i;let t:=stop G n i;let u:=start G n j;let v:=stop G n j
  apart (pos s) (pos t) (pos u) (pos v) ∨
  (incident G n j s ∧ pin (pos s) (pos t) (pos u) (pos v) (pos s)) ∨
  (incident G n j t ∧ pin (pos s) (pos t) (pos u) (pos v) (pos t))
instance [DecidableEq V] [DecidableEq E] (i j:Arc n):Decidable (guard G n pos i j):=by
  unfold guard incident;infer_instance

def checked (inj:Function.Injective pos) (nonzero:∀i,start G n i≠stop G n i)
    (clear:∀i v,boxed (pos (start G n i)) (pos (stop G n i)) (pos v)→incident G n i v)
    (safe:∀i j,i≠j→guard G n pos i j):Drawing G where
  bends:=n
  pos:=pos
  unique_:=inj
  nonzero:=nonzero
  noVertex i v h:=clear i v (on_integer h)
  noCross i j distinct p h₁ h₂:=by
    have ab:=on_box h₁;have cd:=on_box h₂
    rcases safe i j distinct with free|⟨shared,at_⟩|⟨shared,at_⟩
    · exact (disjoint_ free ab cd).elim
    · exact ⟨_,.inl rfl,shared,single at_ ab cd⟩
    · exact ⟨_,.inr rfl,shared,single at_ ab cd⟩

end Paper7.DegreeThreeHamiltonian.PlaneDrawing
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.checked
