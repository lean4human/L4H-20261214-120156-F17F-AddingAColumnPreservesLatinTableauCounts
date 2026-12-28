import Target

namespace ExtendLatin
abbrev Grid := ℕ → ℕ → ℕ
variable {w : ℕ → ℕ} {A B : Grid} {t x i j c h : ℕ}
def flip (x y : ℕ) := if y = 0 then x else if y = x then 0 else y

@[simp] theorem flip0 : flip x 0 = x := by simp [flip]
@[simp] theorem flipX : flip x x = 0 := by simp [flip]
@[simp] theorem flipFlip (x y : ℕ) : flip x (flip x y) = y := by
  by_cases h : y=0
  · subst y; simp
  by_cases g : y=x
  · subst y; simp
  simp [flip,h,g]

structure Good (w : ℕ → ℕ) (h t : ℕ) (A : Grid) : Prop where
  bound : ∀ i, i<h → ∀ c, c ≤ w i → A i c ≤ w i
  row : ∀ i, i<h → ∀ c d, c ≤ w i → d ≤ w i → A i c = A i d → c=d
  col : ∀ i j, i<h → j<h → ∀ c, 0<c → c ≤ w i → c ≤ w j → A i c = A j c → i=j
  fresh : ∀ i, i<h → (A i 0 = 0 ↔ t ≤ i)
  used : ∀ i j, i<t → j<t → A i 0 = A j 0 → i=j
  avoid : ∀ i j, i<t → t ≤ j → j<h → A i 0 ≠ A j 1

inductive Reach (w : ℕ → ℕ) (A : Grid) (t x : ℕ) : ℕ → Prop
| root : Reach w A t x t
| step {i j c : ℕ} : Reach w A t x i → j ≤ t → 0<c → c ≤ w i → c ≤ w j →
    A i c = x → A j c = 0 → Reach w A t x j

theorem Reach.le (a : Reach w A t x i) : i ≤ t := by
  cases a with
  | root => exact le_rfl
  | step _ e => exact e

theorem prev (a : Good w h t A) (ht : t<h) (r : Reach w A t x i)
    (p : 0<c) (q : c ≤ w i) (z : A i c = 0) :
    ∃ j, Reach w A t x j ∧ c ≤ w j ∧ A j c = x := by
  cases r with
  | root =>
    have e := a.row t ht c 0 q (Nat.zero_le _) (z.trans ((a.fresh t ht).mpr le_rfl).symm)
    omega
  | @step j i d b l _ f g v u =>
    have e := a.row i (by omega) c d q g (z.trans u.symm)
    subst d
    exact ⟨j,b,f,v⟩

noncomputable def turn (w : ℕ → ℕ) (A : Grid) (t x : ℕ) : Grid := by
  classical
  exact fun i c => if Reach w A t x i then flip x (A i c) else A i c

theorem onPath (r : Reach w A t x i) (c : ℕ) : turn w A t x i c = flip x (A i c) := by
  classical
  simp [turn,r]
theorem offPath (r : ¬ Reach w A t x i) (c : ℕ) : turn w A t x i c = A i c := by
  classical
  simp [turn,r]
theorem beyond (p : t < i) (c : ℕ) : turn w A t x i c = A i c :=
  offPath (fun r => Nat.not_lt_of_ge r.le p) c
end ExtendLatin
namespace ExtendLatin
variable {w : ℕ → ℕ} {A B : Grid} {t x i j c h : ℕ}

theorem mixed (a : Good w h t A) (ht : t<h) (r : Reach w A t x i)
    (s : ¬ Reach w A t x j) (v : j<h)
    (p : 0<c) (q : c ≤ w i) (l : c ≤ w j)
    (e : turn w A t x i c = turn w A t x j c) : i=j := by
  rw [onPath r,offPath s] at e
  have u := r.le
  unfold flip at e
  split at e
  · rename_i b
    obtain ⟨k,g,f,d⟩ := prev a ht r p q b
    have k1 := g.le
    have k2 := a.col k j (by omega) v c p f l (d.trans e)
    subst k
    exact (s g).elim
  split at e
  · rename_i b
    have j1 : j ≤ t := by
      by_cases j2 : t ≤ j
      · have z := a.row j v c 0 l (Nat.zero_le _) (e.symm.trans ((a.fresh j v).mpr j2).symm)
        omega
      omega
    exact (s (.step r j1 p q l b e.symm)).elim
  exact a.col i j (by omega) v c p q l e

theorem preserves (a : Good w h t A) (ht : t<h)
    (hw : ∀ i j, i ≤ j → j<h → w j ≤ w i)
    (hp : ∀ i, i<h → 0<w i) :
    Good w h (t+1) (turn w A t (A t 1)) := by
  let x := A t 1
  have hx : x ≠ 0 := by
    intro r
    have g := a.row t ht 1 0 (hp t ht) (Nat.zero_le _) (r.trans ((a.fresh t ht).mpr le_rfl).symm)
    omega
  have old (i : ℕ) (l : i<t) : turn w A t x i 0 = A i 0 := by
    by_cases b : Reach w A t x i
    · have e : A i 0 ≠ 0 := fun q => Nat.not_le_of_lt l ((a.fresh i (by omega)).mp q)
      have u : A i 0 ≠ x := a.avoid i t l le_rfl ht
      rw [onPath b]; simp [flip,e,u]
    exact offPath b 0
  have new : turn w A t x t 0 = x := by
    rw [onPath .root,(a.fresh t ht).mpr le_rfl,flip0]
  change Good w h (t+1) (turn w A t x)
  constructor
  · intro i hi c hc
    by_cases r : Reach w A t x i
    · rw [onPath r]; unfold flip
      split
      · exact Nat.le_trans (a.bound t ht 1 (hp t ht)) (hw i t r.le ht)
      split
      · exact Nat.zero_le _
      exact a.bound i hi c hc
    rw [offPath r]; exact a.bound i hi c hc
  · intro i hi c d hc hd e
    apply a.row i hi c d hc hd
    by_cases r : Reach w A t x i
    · rw [onPath r,onPath r] at e
      simpa only [flipFlip] using congrArg (flip x) e
    rwa [offPath r,offPath r] at e
  · intro i j hi hj c p q l e
    by_cases r : Reach w A t x i <;> by_cases s : Reach w A t x j
    · rw [onPath r,onPath s] at e
      apply a.col i j hi hj c p q l
      simpa only [flipFlip] using congrArg (flip x) e
    · exact mixed a ht r s hj p q l e
    · exact (mixed a ht s r hi p l q e.symm).symm
    rw [offPath r,offPath s] at e
    exact a.col i j hi hj c p q l e
  · intro i hi
    rcases Nat.lt_trichotomy i t with l | rfl | l
    · rw [old i l,a.fresh i hi]; omega
    · rw [new]; simp [hx]
    rw [beyond l,a.fresh i hi]; omega
  · intro i j hi hj e
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with b | rfl <;>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with d | rfl
    · rw [old i b,old j d] at e
      exact a.used i j b d e
    · rw [old i b,new] at e
      exact (a.avoid _ _ b le_rfl ht e).elim
    · rw [new,old j d] at e
      exact (a.avoid _ _ d le_rfl ht e.symm).elim
    rfl
  · intro i j hi hj g
    rw [beyond (show t<j by omega)]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with b | rfl
    · rw [old i b]; exact a.avoid i j b (by omega) g
    rw [new]
    intro e
    have u := a.col _ _ ht g 1 (by decide) (hp _ ht) (hp _ g) e
    omega
end ExtendLatin
namespace ExtendLatin
variable {w : ℕ → ℕ} {A B : Grid} {t x i j c h : ℕ}
theorem traceBack (a : Good w h t B) (ht : t<h)
    (e : turn w A t x = turn w B t x) (r : Reach w A t x i) : Reach w B t x i := by
  induction r with
  | root => exact .root
  | @step i j c b l p q g u v ih =>
    have w1 := congrFun (congrFun e i) c
    rw [onPath b,onPath ih,u] at w1
    have s : B i c = x := by simpa using congrArg (flip x) w1.symm
    by_cases f : Reach w B t x j
    · exact f
    have w2 := congrFun (congrFun e j) c
    rw [onPath (Reach.step b l p q g u v),offPath f,v,flip0] at w2
    have il := b.le
    have ij := a.col i j (by omega) (by omega) c p q g (s.trans w2)
    exact ij ▸ ih

theorem turnInj (a : Good w h t A) (b : Good w h t B) (ht : t<h)
    (e : turn w A t (A t 1) = turn w B t (B t 1)) : A = B := by
  have f := congrFun (congrFun e t) 0
  rw [onPath .root,onPath .root,(a.fresh t ht).mpr le_rfl,(b.fresh t ht).mpr le_rfl,flip0,flip0] at f
  rw [f] at e
  funext i c
  have g := congrFun (congrFun e i) c
  by_cases r : Reach w A t (B t 1) i
  · rw [onPath r,onPath (traceBack b ht e r)] at g
    simpa using congrArg (flip (B t 1)) g
  have s : ¬ Reach w B t (B t 1) i := fun h => r (traceBack a ht e.symm h)
  rwa [offPath r,offPath s] at g

noncomputable def run (w : ℕ → ℕ) (A : Grid) : ℕ → Grid
  | 0 => A
  | n+1 => turn w (run w A n) n (run w A n n 1)

structure Width (w : ℕ → ℕ) (h : ℕ) : Prop where
  mono : ∀ i j, i ≤ j → j<h → w j ≤ w i
  pos : ∀ i, i<h → 0<w i

theorem runGood (d : Width w h) (a : Good w h 0 A) (p : t ≤ h) : Good w h t (run w A t) := by
  induction t with
  | zero => exact a
  | succ n u => exact preserves (u (by omega)) p d.mono d.pos

theorem runInj (d : Width w h) (a : Good w h 0 A) (b : Good w h 0 B)
    (p : t ≤ h) (e : run w A t = run w B t) : A = B := by
  induction t with
  | zero => exact e
  | succ n u =>
    have g : n ≤ h := by omega
    exact u g (turnInj (runGood d a g) (runGood d b g) p e)
end ExtendLatin
namespace ExtendLatin
open DaughertyConjecture62
variable {r : List ℕ}
def len (r : List ℕ) (i : ℕ) := r[i]?.getD 0
theorem len_at {i : ℕ} (hi : i < r.length) : len r i = r[i] := by
  simp [len,List.getElem?_eq_getElem hi]

theorem widths (d : IsPartition r) : Width (len r) r.length := by
  constructor
  · intro i j l u
    rcases l.eq_or_lt with rfl | b
    · exact le_rfl
    rw [len_at u,len_at (b.trans u)]
    exact List.pairwise_iff_getElem.mp d.1 i j (b.trans u) u b
  · intro i hi
    rw [len_at hi]
    exact d.2 _ (List.getElem_mem hi)

def start (T : Tableaux r) (i c : ℕ) : ℕ :=
  if h : i < r.length then
    if l : 0 < c ∧ c ≤ r[i] then
      (T.val ⟨i,h⟩ ⟨c-1,by change c-1 < r[i]; omega⟩).val + 1
    else c
  else c

theorem valAt (T : Tableaux r) (i c : ℕ) (h : i < r.length)
    (p : 0 < c) (l : c ≤ len r i) :
    start T i c = (T.val ⟨i,h⟩ ⟨c-1,by rw [len_at h] at l; change c-1 < r[i]; omega⟩).val+1 := by
  rw [len_at h] at l
  simp [start,h,l,p]

@[simp] theorem zeroAt (T : Tableaux r) (i : ℕ) : start T i 0 = 0 := by
  unfold start; split <;> simp

theorem initGood (T : Tableaux r) : Good (len r) r.length 0 (start T) := by
  constructor
  · intro i h c l
    by_cases p : 0<c
    · rw [valAt T i c h p l]
      apply Nat.le_trans _ (len_at h).ge
      exact Fin.isLt _
    rw [show c=0 by omega,zeroAt]; omega
  · intro i h c d l u e
    by_cases p : 0<c <;> by_cases q : 0<d
    · rw [valAt T i c h p l,valAt T i d h q u] at e
      have b := T.property.1 ⟨i,h⟩ (Fin.ext (Nat.succ.inj e))
      have g : c-1=d-1 := congrArg Fin.val b
      omega
    · rw [valAt T i c h p l,show d=0 by omega,zeroAt] at e
      omega
    · rw [valAt T i d h q u,show c=0 by omega,zeroAt] at e
      omega
    omega
  · intro i j hi hj c p l u e
    rw [valAt T i c hi p l,valAt T j c hj p u] at e
    exact congrArg Fin.val (T.property.2 ⟨i,hi⟩ ⟨j,hj⟩ _ _ rfl (Nat.succ.inj e))
  · simp
  · omega
  · omega

theorem startInj {T U : Tableaux r} (e : start T = start U) : T=U := by
  apply Subtype.ext
  funext i j
  obtain ⟨i,h⟩ := i
  obtain ⟨j,g⟩ := j
  have u : j+1 ≤ len r i := by rw [len_at h]; exact g
  have b := congrFun (congrFun e i) (j+1)
  rw [valAt T i _ h (by omega) u,valAt U i _ h (by omega) u] at b
  exact Fin.ext (Nat.succ.inj b)
end ExtendLatin
namespace ExtendLatin
open DaughertyConjecture62
variable {r : List ℕ} {k : ℕ} {A : Grid}
theorem outside (d : Width (len r) r.length) (T : Tableaux r) (n : ℕ) (hn : n ≤ r.length)
    (i c : ℕ) (e : ¬ (i < r.length ∧ c ≤ len r i)) : run (len r) (start T) n i c = c := by
  induction n with
  | zero =>
    change start T i c = c
    unfold start
    split
    · rename_i u
      have l : ¬ c ≤ r[i] := fun g => e ⟨u,by rwa [len_at u]⟩
      simp [l]
    rfl
  | succ n ih =>
    have u : n ≤ r.length := by omega
    rw [run]
    by_cases b : Reach (len r) (run (len r) (start T) n) n (run (len r) (start T) n n 1) i
    · rw [onPath b,ih u]
      have g := b.le
      have f := d.mono i n g hn
      have l := (runGood d (initGood T) u).bound n hn 1 (d.pos n hn)
      have v : len r i < c := by omega
      unfold flip; split_ifs <;> omega
    rw [offPath b,ih u]

theorem large (r : List ℕ) (k : ℕ) : r.length ≤ (addColumn r k).length := by
  simp [addColumn]
theorem size {i : ℕ} (h : i < (addColumn r k).length) :
    (addColumn r k)[i] = len r i + 1 := by
  by_cases u : i < r.length
  · rw [len_at u]
    simp [addColumn,List.getElem_append_left, u]
  · have l : (r.map Nat.succ).length ≤ i := by simpa using Nat.le_of_not_gt u
    simp [addColumn,List.getElem_append_right l,len,List.getElem?_eq_none (Nat.le_of_not_gt u)]

def outVal (r : List ℕ) (A : Grid) (i c : ℕ) := if i<r.length then A i c else 0

def output (a : Good (len r) r.length r.length A) (k : ℕ) (b : k ≤ r.length+1) :
    Tableaux (addColumn r k) := by
  have w (i : Fin (addColumn r k).length) (j : Fin (addColumn r k)[i]) :
      j.val ≤ len r i.val := by
    have h := j.isLt
    change j.val < (addColumn r k)[i.val] at h
    rw [size i.isLt] at h
    omega
  have l : (addColumn r k).length ≤ r.length+1 := by simp [addColumn]; omega
  refine ⟨fun i j => ⟨outVal r A i.val j.val,?_⟩,?_,?_⟩
  · change outVal r A i.val j.val < (addColumn r k)[i.val]
    rw [size i.isLt]
    unfold outVal
    split
    · rename_i h; exact Nat.lt_succ_of_le (a.bound _ h _ (w i j))
    omega
  · intro i j g e
    have v : outVal r A i.val j.val = outVal r A i.val g.val := congrArg Fin.val e
    apply Fin.ext
    by_cases hi : i.val < r.length
    · simp only [outVal,hi,ite_true] at v
      exact a.row _ hi _ _ (w i j) (w i g) v
    have z : len r i.val = 0 := by simp [len,List.getElem?_eq_none (Nat.le_of_not_gt hi)]
    have u := w i j
    have t := w i g
    omega
  · intro i j c g e v
    change outVal r A i.val c.val = outVal r A j.val g.val at v
    have p := w i c
    have q := w j g
    rw [← e] at q v
    apply Fin.ext
    by_cases hi : i.val < r.length <;> by_cases hj : j.val < r.length <;>
      simp only [outVal,hi,hj,ite_true,ite_false] at v
    · by_cases z : c.val=0
      · rw [z] at v; exact a.used _ _ hi hj v
      exact a.col _ _ hi hj _ (by omega) p q v
    · have z : len r j.val = 0 := by simp [len,List.getElem?_eq_none (Nat.le_of_not_gt hj)]
      rw [show c.val=0 by omega] at v
      exact (Nat.not_le_of_lt hi ((a.fresh _ hi).mp v)).elim
    · have z : len r i.val = 0 := by simp [len,List.getElem?_eq_none (Nat.le_of_not_gt hi)]
      rw [show c.val=0 by omega] at v
      exact (Nat.not_le_of_lt hj ((a.fresh _ hj).mp v.symm)).elim
    omega
end ExtendLatin
namespace ExtendLatin
open DaughertyConjecture62
variable {r : List ℕ} {k : ℕ}

noncomputable def extend (d : IsPartition r) (b : k ≤ r.length+1) (T : Tableaux r) :=
  output (runGood (widths d) (initGood T) le_rfl) k b

theorem inject (d : IsPartition r) (b : k ≤ r.length+1) :
    Function.Injective (extend d b) := by
  intro T U e
  apply startInj
  apply runInj (widths d) (initGood T) (initGood U) (le_refl r.length)
  funext i c
  by_cases f : i < r.length ∧ c ≤ len r i
  · have l := Nat.lt_of_lt_of_le f.1 (large r k)
    let j : Fin (addColumn r k).length := ⟨i,l⟩
    have q : c < (addColumn r k)[j] := by
      change c < (addColumn r k)[j.val]
      rw [size j.isLt]
      exact Nat.lt_succ_of_le f.2
    have z := congrArg (fun X : Tableaux (addColumn r k) => (X.val j ⟨c,q⟩).val) e
    change outVal r (run (len r) (start T) r.length) i c =
      outVal r (run (len r) (start U) r.length) i c at z
    simpa only [outVal,f.1,ite_true] using z
  rw [outside (widths d) T _ le_rfl i c f,outside (widths d) U _ le_rfl i c f]

end ExtendLatin
