import Paper7.DNNFOriginalPublicNodeOrigins

/-! Interpreting the original ordinal in each generated row gives the
identical bit circuit used by the sparse normalizer, including all
identity slots and the bridge to the empty root. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins
open OrdinarySource BitRows WordSimulation OrdinaryFile.Writer

def flatRows : RecordPlan I a w→List (Block I (RecordPin a w))
  | .leaf x=>[x]
  | .one p x=>flatRows p++[x]
  | .two p q x=>flatRows p++flatRows q++[x]

theorem flat_length (p : RecordPlan I a w) : (flatRows p).length=p.layout.count:=by
  induction p <;> simp_all [flatRows,RecordPlan.layout,Layout.count,Nat.add_assoc]

theorem flat_index (p : RecordPlan I a w) (n : ℕ) (h : n<p.layout.count) :
    (flatRows p)[n]'((flat_length p).symm ▸ h)=p.atIndex n:=by
  induction p generalizing n with
  | leaf x=>
    change n<1 at h
    obtain rfl : n=0:=by omega
    rfl
  | one p x ih=>
    by_cases before : n<p.layout.count
    · simp only [flatRows,List.getElem_append_left ((flat_length p).symm ▸ before),
        RecordPlan.atIndex,if_pos before];exact ih n before
    · have eq : n=p.layout.count:=by change n<p.layout.count+1 at h;omega
      subst n
      simp [flatRows,RecordPlan.atIndex,List.getElem_append_right (flat_length p).le,flat_length]
  | two p q x hp hq=>
    by_cases left : n<p.layout.count
    · have both : n<(flatRows p++flatRows q).length:=by simp only [List.length_append,flat_length];omega
      simp only [flatRows,List.getElem_append_left both,List.getElem_append_left ((flat_length p).symm ▸ left),
        RecordPlan.atIndex,if_pos left];exact hp n left
    · have past : (flatRows p).length≤n:=by rw [flat_length];omega
      by_cases right : n<p.layout.count+q.layout.count
      · have before : n<(flatRows p++flatRows q).length:=by simpa only [List.length_append,flat_length] using right
        simp only [flatRows,List.getElem_append_left before,List.getElem_append_right past,flat_length,
          RecordPlan.atIndex,if_neg left,if_pos right];exact hq _ (by omega)
      · have eq : n=p.layout.count+q.layout.count:=by change n<p.layout.count+q.layout.count+1 at h;omega
        subst n
        simp [flatRows,RecordPlan.atIndex,left,flat_length]

def bank (data : ℕ→SiteData I a w) (p : Option ℕ) : Block I (Bank a w):=
  p.elim (emptyBank a w) (fun i=>(data i).coords)

def fields (data : ℕ→SiteData I a w) : Row w→Block I (RecordPin a w)
  | .leaf i=>basicRecord .leaf (data i).coords (data i).allowed
  | .edge c p j=>edgeRecord j (data c).coords (bank data p)
  | .lift p=>basicRecord .pass (bank data p) (allRows I w)
  | .join p=>basicRecord .join (data p).coords (allRows I w)

theorem stages_rows (data : ℕ→SiteData I a w) (c : ℕ) (p : Option ℕ)
    (base : RecordPlan I a w) (n : ℕ) (fit : n≤w) :
    flatRows (slotsPlan (data c).coords (bank data p) base n fit)=flatRows base++(stages c p n fit).map (fields data):=by
  induction n with
  | zero=>simp [slotsPlan,stages]
  | succ n ih=>simp [slotsPlan,flatRows,stages,ih (by omega),fields,List.append_assoc]

theorem bridge_rows (data : ℕ→SiteData I a w) (c : ℕ) (p : Option ℕ) (base : RecordPlan I a w) :
    flatRows (bridgePlan (data c).coords (bank data p) base)=flatRows base++(bridge w c p).map (fields data):=by
  simp [bridgePlan,flatRows,stages_rows,bridge,fields,List.append_assoc]

theorem plan_rows (data : ℕ→SiteData I a w) (s : Shape V) (start : ℕ) :
    flatRows (fromSites s (fun i=>data (ordinal s start i)))=(interior w s start).map (fields data):=by
  induction s generalizing start with
  | bag b=>rfl
  | attach l r hl hr=>
    let mid:=start+leaves l
    change (flatRows (fromSites l (fun i=>data (ordinal l start i)))++
      flatRows (bridgePlan (data (ordinal r mid (topSite r))).coords (data (ordinal l start (topSite l))).coords
        (fromSites r (fun i=>data (ordinal r mid i)))))++
      [basicRecord .join (data (ordinal l start (topSite l))).coords (allRows I w)]=_
    rw [first_ordinal,first_ordinal]
    have br:=bridge_rows data mid (some start) (fromSites r (fun i=>data (ordinal r mid i)))
    change flatRows (bridgePlan (data mid).coords (data start).coords _) = _ at br
    rw [br,hl,hr]
    simp [interior,mid,fields,List.append_assoc]

theorem recorded (data : ℕ→SiteData I a w) (s : Shape V) :
    (generate w (postorder s)).map (fields data)=flatRows (originalPlan s (fun i=>data (ordinal s 0 i))):=by
  rw [generated,List.map_append,←plan_rows,originalPlan,first_ordinal]
  exact (bridge_rows data 0 none _).symm

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.recorded
