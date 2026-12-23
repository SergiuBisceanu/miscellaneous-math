# Catalogue labels are the only part of the argument that needs a library.
# Points are the 16 binary matrices in row order, including zero.
CheckSquare := function()
    local points, move, tr, turn, flip, A, B, C, T, x, groups, labels, i, G;
    points := Tuples([0,1],4);
    move := f -> PermList(List(points,x -> Position(points,f(x) mod 2)));
    tr := move(x -> x{[1,3,2,4]});
    turn := move(x -> [x[3],x[4],x[1]+x[3],x[2]+x[4]]);
    flip := move(x -> x{[3,4,1,2]});
    A := Group(turn,flip);
    B := ClosureGroup(A,A^tr);
    C := ClosureGroup(B,tr);
    T := Group(List(IdentityMat(4),v -> move(x -> x+v)));
    groups := [A,B,C];
    labels := [[96,227],[576,8654],[1152,157849]];
    for i in [1..3] do
        G := ClosureGroup(T,groups[i]);
        if IdGroup(G) <> labels[i] then Error("unexpected library label"); fi;
        Print(Size(groups[i]), "  ", IdGroup(G), "\n");
    od;
end;;
CheckSquare();

# Independent checks of the two classical inputs. The action on nonzero
# vectors is faithful. No large automorphism group from the tower is needed.
CheckBinary := function(r)
    local L, P, c;
    L := GL(r,2);
    P := Action(L,Filtered(Elements(GF(2)^r),v -> not IsZero(v)),OnRight);
    if not (Size(P) = Size(L) and IsSimpleGroup(P)) then Error("simplicity"); fi;
    c := Size(AutomorphismGroup(P));
    if c <> 2 * Size(P) then Error("outer index"); fi;
    Print("GL(",r,",2) is simple of order ",Size(P),", automorphism group order ",c,"\n");
end;;
CheckBinary(3);
CheckBinary(4);
