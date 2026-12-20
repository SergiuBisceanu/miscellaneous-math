"""Add the numerical tables to the compiled note, leaving page content alone."""
import argparse
from pathlib import Path
from pypdf import PdfReader, PdfWriter
from pypdf.generic import NameObject, TextStringObject, NumberObject

ROOT = Path(__file__).resolve().parent
FILES = (
    ("measurements/olsen-fig1.csv", "Olsen et al. (2006), Fig. 1. Thirteen digitized estimates in mm and mT."),
    ("results/both_drives.csv", "Simulated upper and lower readings in microtesla at 42 angles per body, for two applied fields of 1 mT."),
    ("results/templates.csv", "Three nominal 42-site templates used for classification, in microtesla."),
    ("results/offset_maps.csv", "Simulated half-differences at all 42 sites for 41 common displacements per shape, in microtesla."),
    ("results/margins.csv", "Noiseless decisions and scan tolerance for each shape and displacement. dx_thousandths gives thousandths of the loop radius."),
    ("results/residual_scan.csv", "Simulated scans at 336 angles with the first harmonic removed, in microtesla."),
    ("results/equal_budget.csv", "Simulated errors at one pair, 42 repeats and 42 angles. Displacement is in loop radii."),
    ("results/refinement.csv", "Horizontal numerical convergence. Fields are normalized to the applied field."),
    ("axial/axial_refinement.csv", "Axial sheet integration compared with the circular filament. Field errors are in loop units."),
)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input",type=Path)
    parser.add_argument("output",type=Path)
    opts=parser.parse_args()
    if opts.input.resolve()==opts.output.resolve():
        parser.error("Use a separate output path")
    p=PdfReader(opts.input)
    assert len(p.pages)==7
    w=PdfWriter(clone_from=p)
    w.add_metadata({"/Subject":"Magnetostatic shape determination, a zero-flux family and a two-probe experiment",
                    "/Keywords":"inverse magnetostatics, perfect diamagnetism, torus, circulation, magnetic flux"})
    w.root_object[NameObject("/Lang")]=TextStringObject("en-GB")
    for path,desc in FILES:
        f=ROOT/path
        data=f.read_bytes()
        a=w.add_attachment(filename=f.name,data=data)
        a.description=TextStringObject(desc)
        a.size=NumberObject(len(data))
        a.subtype=NameObject("/text/csv")
    with opts.output.open('wb') as out:
        w.write(out)
    result=PdfReader(opts.output)
    assert len(result.pages)==len(p.pages)
    assert result.metadata.title==p.metadata.title
    assert result.metadata.author==p.metadata.author
    assert len(result.outline)==len(p.outline)
    assert set(result.named_destinations)==set(p.named_destinations)
    for x,y in zip(p.pages,result.pages):
        assert x.get_contents().get_data()==y.get_contents().get_data()
    for path,desc in FILES:
        f=ROOT/path
        assert result.attachments[f.name]==[f.read_bytes()]
    print(f"{opts.output.name}  |  {len(result.pages)} pages  |  {len(FILES)} verified data tables")

if __name__=="__main__":
    main()
